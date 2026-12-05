import Lean
import QdVol6Core

open Lean

private def classifyAxioms (ax : Array Name) : String :=
  if ax.any (fun n => n == ``sorryAx || n == `sorryAx) then
    "SORRY"
  else if ax.any (fun n =>
      n == `Lean.ofReduceBool || n == `Lean.trustCompiler ||
      n == `ofReduceBool || n == `trustCompiler) then
    "SAT_LRAT_CERT"
  else if ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) then
    "KERNEL_ONLY"
  else
    "NON_KERNEL_AXIOM"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `QdVol6Core }] {} 0
  let targetPrefix : Name := `QuantumDilatonVol6
  let candidates : Array (String × Name) := env.constants.fold (init := #[]) fun acc n info =>
    if targetPrefix.isPrefixOf n && !n.isInternal then
      match info with
      | .thmInfo _ => acc.push (n.toString, n)
      | _ => acc
    else
      acc
  let sorted := candidates.qsort (fun a b => a.1 < b.1)
  let coreCtx : Core.Context := {
    fileName := "<qd_vol6_audit>"
    fileMap := FileMap.ofString ""
    currNamespace := Name.anonymous
    openDecls := []
  }
  let coreSt : Core.State := { env := env }
  let mut entries : Array Json := #[]
  let mut kernelOnly : Nat := 0
  let mut satCert : Nat := 0
  let mut sorryCount : Nat := 0
  let mut otherCount : Nat := 0
  for (nameStr, n) in sorted do
    let (ax, _) ← Core.CoreM.toIO (Lean.collectAxioms n) coreCtx coreSt
    let status := classifyAxioms ax
    if status == "SORRY" then
      sorryCount := sorryCount + 1
    else if status == "SAT_LRAT_CERT" then
      satCert := satCert + 1
    else if status == "KERNEL_ONLY" then
      kernelOnly := kernelOnly + 1
    else
      otherCount := otherCount + 1
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!.toString
      | none => env.mainModule.toString
    let entry := Json.mkObj [
      ("name", toJson nameStr),
      ("module", toJson modName),
      ("status", toJson status),
      ("axioms", toJson (ax.toList.map Name.toString))
    ]
    entries := entries.push entry
  let total := sorted.size
  let pass := total > 0 && kernelOnly == total && sorryCount == 0 && satCert == 0 && otherCount == 0
  let manifest := Json.mkObj [
    ("series", toJson "Quantum Dilaton Special Series"),
    ("volume", toJson "Vol. VI"),
    ("refCode", toJson "QD-SPECIAL-VOL-VI-HOLOGRAPHIC-QCD-CROSSOVER-2026"),
    ("version", toJson "1.0.0"),
    ("leanToolchain", toJson "leanprover/lean4:v4.36.0"),
    ("preprintDoi", toJson "10.5281/zenodo.24852272"),
    ("softwareDoi", toJson "10.5281/zenodo.24857356"),
    ("totalTheorems", toJson total),
    ("kernelOnly", toJson kernelOnly),
    ("satCert", toJson satCert),
    ("sorryCount", toJson sorryCount),
    ("otherAxioms", toJson otherCount),
    ("status", toJson (if pass then "PASS" else "FAIL")),
    ("theorems", Json.arr entries)
  ]
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/proof-manifest.json" (manifest.pretty ++ "\n")
  IO.println s!"QD Vol. VI Lean 4.36.0 Audit Summary"
  IO.println s!"Total: {total} | KernelOnly: {kernelOnly} | SatCert: {satCert} | Sorry: {sorryCount}"
  if !pass then
    throw <| IO.userError "QD Vol. VI audit failed: missing theorems or non-kernel axioms detected."
