#!/bin/bash
# Package the linked upstream x86-64 machine code for macOS. Rosetta runs it on Apple Silicon.
set -euo pipefail
src=$(cd "${1:?con-agua checkout}" && pwd)
mkdir -p "${2:?build directory}"
out=$(cd "$2" && pwd)
llvm=$(cd "${3:?LLVM bin directory (Clang 19+)}" && pwd)
lld=${4:?LLD with the ELF driver}
# Resolve a relative LLD path before leaving the caller's directory; a bare name stays a PATH lookup.
if [[ $lld == */* && $lld != /* ]]; then lld=$PWD/$lld; fi
cd "$out"

"$llvm/clang" --target=x86_64-unknown-linux-gnu -c "$src/checker.s" -o checker.o
# Independently vary both section addresses. Identical bytes at the two placements
# establish that the resulting sections can be embedded at Mach-O link addresses.
for layout in a b; do
  if [[ $layout == a ]]; then code=0x400000; data=0x800000; else code=0x900000; data=0xb00000; fi
  "$lld" -flavor gnu -m elf_x86_64 --entry=ca_start -Ttext="$code" \
    --section-start=".rodata=$data" checker.o -o "checker-$layout.elf"
  "$llvm/llvm-objcopy" --dump-section ".text=text-$layout.bin" \
    --dump-section ".rodata=rodata-$layout.bin" "checker-$layout.elf"
done
cmp text-a.bin text-b.bin
cmp rodata-a.bin rodata-b.bin

# Use the ELF object's section-relative offsets as the System V entry points.
{
  echo '.text'
  echo 'Lcode: .incbin "text-a.bin"'
  echo '.const'
  echo 'Ldata: .incbin "rodata-a.bin"'
  "$llvm/llvm-nm" -n -g --defined-only checker.o | awk '
    $2 == "T" || $2 == "R" {
      print ".globl _" $3; print "_" $3 " = " ($2 == "T" ? "Lcode" : "Ldata") " + 0x" $1
    }'
} > checker-macho.s
"$llvm/clang" -arch x86_64 -isysroot "$(xcrun --show-sdk-path)" -std=gnu23 -O2 \
  -DMADV_HUGEPAGE=MADV_NORMAL -pthread "$src/main.c" checker-macho.s -o checker
"$llvm/llvm-objcopy" --dump-section '__TEXT,__text=linked-text.bin' \
  --dump-section '__TEXT,__const=linked-const.bin' checker
python3 - <<'PY'
from pathlib import Path
for linked, upstream in [('linked-text.bin', 'text-a.bin'), ('linked-const.bin', 'rodata-a.bin')]:
    original = Path(upstream).read_bytes()
    if Path(linked).read_bytes().count(original) != 1:
        raise SystemExit(f'{upstream} missing or duplicated in {linked}')
    print(f'{linked} contains all {len(original):,} linked ELF bytes')
PY
file checker
shasum -a 256 checker text-a.bin rodata-a.bin
