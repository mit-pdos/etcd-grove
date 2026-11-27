/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/cloneCommittedEntries.lean` (raft.go,
etcd-io/etcd#22496): `nil` when empty, else `make` and `copy`. Lean-first; pr-nocrash etcd#22496
(2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cloneCommittedEntries

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem cloneCommittedEntries.wp_proof : cloneCommittedEntries.spec (GF := GF) (hG := hG) := by
  intro es ceL
  wp_start as #Hes
  ihave %Hlen := ownSlice_len $$ Hes
  wp_auto
  wp_if_destruct
  · -- `len(ents) == 0`: `nil`
    have h0 : ceL = [] := List.eq_nil_of_length_eq_zero (by word)
    subst h0
    iapply HΦ
    iapply (ownSlice_nil (V := Loc) DFrac.discard)
  · wp_apply wp_slice_make2 (V := Loc) es.len as %cp ⟨Hcp, -⟩
    · ipureintro; word
    wp_apply +noauto wp_slice_copy cp _ es ceL DFrac.discard $$ [$Hcp $Hes] as %n ⟨-, Hcp, -⟩
    have hl : sint.nat es.len = ceL.length := by word
    rw [hl, show List.take (List.replicate ceL.length (zero_val Loc)).length ceL ++
        List.drop ceL.length (List.replicate ceL.length (zero_val Loc)) = ceL by simp]
    ipersist Hcp
    (try wp_auto)
    iapply HΦ
    iexact Hcp

end proof

end EtcdGrove
end Perennial
