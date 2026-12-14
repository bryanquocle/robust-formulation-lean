[CmdletBinding(PositionalBinding = $false)]
param(
    [Parameter(Position = 0, ValueFromRemainingArguments = $true)]
    [string[]]$Files = @(),
    [Parameter()]
    [switch]$NoClipboard,
    [Parameter()]
    [string]$OutFile = "context_bundle.md"
)

$ErrorActionPreference = "Stop"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path

$OutPath = if ([System.IO.Path]::IsPathRooted($OutFile)) {
    $OutFile
} else {
    Join-Path $RepoRoot $OutFile
}

$OutExt = [System.IO.Path]::GetExtension($OutPath).ToLowerInvariant()
$ProtectedExts = @(".lean", ".py", ".csv", ".toml", ".ps1")
if ($ProtectedExts -contains $OutExt) {
    throw "Refusing to overwrite protected source file extension '$OutExt': $OutPath. Pass -OutFile explicitly to a non-source markdown/text path."
}

$RelOut = $OutPath
if ($OutPath.StartsWith($RepoRoot, [System.StringComparison]::OrdinalIgnoreCase)) {
    $RelOut = $OutPath.Substring($RepoRoot.Length).TrimStart('\', '/')
}
Push-Location $RepoRoot
try {
    $Tracked = & git ls-files -- $RelOut
    if ($LASTEXITCODE -eq 0 -and -not [string]::IsNullOrWhiteSpace(($Tracked | Out-String))) {
        throw "Refusing to overwrite Git-tracked file: $OutPath"
    }
} finally {
    Pop-Location
}

$BaseFiles = @("SPEC.md", "STATE.md", "DECISIONS.md")
$TargetFiles = New-Object System.Collections.Generic.List[string]
foreach ($f in $BaseFiles) {
    $TargetFiles.Add($f)
}
foreach ($f in $Files) {
    if (-not $TargetFiles.Contains($f)) {
        $TargetFiles.Add($f)
    }
}

$Sb = New-Object System.Text.StringBuilder
[void]$Sb.AppendLine("# Context Bundle")
[void]$Sb.AppendLine("Generated: $(Get-Date -Format 'yyyy-MM-dd HH:mm:ss K')")
[void]$Sb.AppendLine("Repo: $RepoRoot")
[void]$Sb.AppendLine("")

$PackedCount = 0
foreach ($RelPath in $TargetFiles) {
    $FullPath = if ([System.IO.Path]::IsPathRooted($RelPath)) {
        $RelPath
    } else {
        Join-Path $RepoRoot $RelPath
    }

    if (-not (Test-Path $FullPath)) {
        throw "File not found: $RelPath"
    }

    $Ext = [System.IO.Path]::GetExtension($FullPath).TrimStart(".")
    $Lang = switch ($Ext) {
        "lean" { "lean" }
        "py"   { "python" }
        "ps1"  { "powershell" }
        "csv"  { "csv" }
        "toml" { "toml" }
        "md"   { "markdown" }
        default { "" }
    }

    $Content = Get-Content -Path $FullPath -Raw -Encoding UTF8
    [void]$Sb.AppendLine("---")
    [void]$Sb.AppendLine("## File: $RelPath")
    [void]$Sb.AppendLine("")
    if ($Ext -eq "md") {
        [void]$Sb.AppendLine($Content.TrimEnd())
    } else {
        [void]$Sb.AppendLine("``````$Lang")
        [void]$Sb.AppendLine($Content.TrimEnd())
        [void]$Sb.AppendLine("``````")
    }
    [void]$Sb.AppendLine("")
    $PackedCount++
}

$BundleText = $Sb.ToString()
Set-Content -Path $OutPath -Value $BundleText -Encoding UTF8
if (-not $NoClipboard) {
    Set-Clipboard -Value $BundleText
}

$LineCount = ($BundleText -split "`r?`n").Count
$CharCount = $BundleText.Length
$ClipNote = if ($NoClipboard) { "clipboard skipped (-NoClipboard)" } else { "copied to clipboard" }
Write-Host "Packed $PackedCount files -> $OutPath ($LineCount lines, $CharCount chars; $ClipNote)."
