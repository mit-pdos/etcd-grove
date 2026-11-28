/-
`Model()` and `Gen` (kit.go), proved over the real code (notes/dsv-hraft.md, S5e): `Model()` meets the
register's porcupine model spec `regS` (`ModelDefs.lean`: `wp_step` and the pure simulation `sim_step`,
`ModelSet.lean`); `Gen` gives the kit's inputs.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelDefs
public import Perennial.Proof.github_com.goose_lang.primitive.RandomUint64
public import Perennial.Proof.strconv.Link
public import Proof.strconv.FormatIntDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

theorem Model.wp_proof : Model.spec (GF := GF) (hG := hG) := by
  sorry -- hraft append: re-proved by its stage (append/HANDOFF.md)

/-- `Gen`'s write: a value `"v<c>.<n>"`, short. -/
theorem genPut_ok (id r : w64) :
    HInOk (true, W64 0, [118#8] ++ fmtInt id (W64 10) ++ [46#8] ++
      fmtInt (r / W64 2 % W64 1000000) (W64 10)) := by
  sorry -- hraft append: re-proved by its stage (append/HANDOFF.md)

/-- `Gen`'s read: a way below 3. -/
theorem genGet_ok (r : w64) : HInOk (false, r / W64 2 % W64 3, []) :=
  ⟨by simp only; word, by simp⟩

theorem newGen.wp_proof : newGen.spec (GF := GF) (hG := hG) := by
  sorry -- hraft append: A2

end proof

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
