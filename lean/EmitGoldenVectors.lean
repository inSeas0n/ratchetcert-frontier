/-
  EmitGoldenVectors — Standalone Pure-Init Lean 4.37.0 executable that emits
  `artifacts/golden_vectors.json` (160 balanced vectors: 80 accept + 80 reject across RC01-RC08)
  via `ConstellationCore.WireJson`.
-/
import RatchetCert.Spec.VectorSchema

open RatchetCert.Spec.VectorSchema

def main : IO Unit := do
  IO.println renderAllVectors
