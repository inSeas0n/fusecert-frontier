param(
    [string]$OutDir = ""
)

$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot
if (-not $OutDir) {
    $OutDir = Join-Path $repoRoot 'artifacts\build'
}
New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

$vcvars = 'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat'
if (-not (Test-Path $vcvars)) {
    throw "vcvars64.bat not found at $vcvars"
}

$src = Join-Path $PSScriptRoot 'fusecert_avx512.cpp'
$dll = Join-Path $OutDir 'fusecert_avx512.dll'
$obj = Join-Path $OutDir 'fusecert_avx512.obj'
$lib = Join-Path $OutDir 'fusecert_avx512.lib'

$cmdLine = "`"$vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /MT /LD /W3 `"$src`" /Fo:`"$obj`" /Fe:`"$dll`" /link /IMPLIB:`"$lib`""
& cmd.exe /c $cmdLine
if ($LASTEXITCODE -ne 0) {
    throw "MSVC compile failed with exit code $LASTEXITCODE"
}
Write-Output "Built $dll"
