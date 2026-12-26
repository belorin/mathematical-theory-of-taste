import Lean
import TasteQueue.Bits
import TasteQueue.Targets
import TasteQueue.Fork
import TasteQueue.Concepts
import TasteQueue.BaseText
import TasteQueue.Coin
import TasteQueue.Asking

/-! # 점검

`TasteQueue`에 있는 모든 선언이 Lean의 표준 공리 셋(`propext`, `Classical.choice`,
`Quot.sound`)에만 기대는지 빌드할 때마다 확인한다. 증명을 비워 두면 여기서 빌드가 멈춘다.
-/

open Lean Elab Command in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  let mut without := 0
  for (name, info) in (← getEnv).constants.toList do
    unless (`TasteQueue).isPrefixOf name && !name.isInternal do continue
    let used ← collectAxioms name
    for a in used do
      unless standard.contains a do
        throwError "{name}: 표준이 아닌 가정 {a}에 기댄다"
    if let .thmInfo _ := info then
      theorems := theorems + 1
      if used.isEmpty then without := without + 1
  logInfo m!"TasteQueue: 정리 {theorems}개(자동으로 생긴 보조정리 포함)를 확인했다. \
    {without}개는 어떤 공리에도 기대지 않고, 나머지는 표준 공리에만 기댄다."
