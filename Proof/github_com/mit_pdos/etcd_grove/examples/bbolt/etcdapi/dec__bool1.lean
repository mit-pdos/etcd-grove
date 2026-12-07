/-
Lean-first (no Rocq counterpart).

The proof of `dec.bool1`: `byte1`, compared with 0.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem dec.bool1.wp_proof (wp_byte1 : dec.byte1.spec (GF := GF) (hG := hG)) :
    dec.bool1.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  try wp_auto
  wp_apply wp_byte1 $$ [$Hd] as %x ⟨%rest', %ok', Hd, %Hx⟩
  try wp_auto
  iapply HΦ
  iexists rest', ok'
  iframe
  ipureintro
  rcases bs with _ | ⟨b, t⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Hx; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Hx; exact ⟨rfl, rfl, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
