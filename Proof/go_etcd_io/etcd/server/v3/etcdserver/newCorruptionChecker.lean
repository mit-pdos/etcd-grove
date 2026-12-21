/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/newCorruptionChecker.lean`: `newCorruptionChecker(lg,
s, storage)` (`corrupt.go`), an allocation of `&corruptionChecker{lg, hasherAdapter{s, storage}}`.
Lean-first (no Rocq counterpart); the server-construction unit, stage N0 (2026-10-16), for
`NewServer`; until prove-etcdserver (2026-11-20) a names-only trust-boundary axiom.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newCorruptionChecker

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem newCorruptionChecker.wp_proof : newCorruptionChecker.spec (GF := GF) (hG := hG) := by
  intro lg s h
  wp_start
  iapply wp_fupd
  wp_auto
  ihave %hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  imod (update_into_persistently (P := structFieldRef corruptionChecker go!"lg" «$r0_ptr» ↦ lg))
    $$ lg with #Hlg
  imod (update_into_persistently (P := structFieldRef corruptionChecker go!"hasher" «$r0_ptr» ↦
    (interface.mkOk hasherAdapter.ty #(hasherAdapter.mk s h)))) $$ hasher with #Hhz
  imod (sync.init_RWMutex (CorruptionCheck.latestP (GF := GF) «$r0_ptr») (E := ⊤)
      (structFieldRef corruptionChecker go!"mux" «$r0_ptr»)) $$ [latestRevisionChecked] mux with Hslots
  · inext; unfold CorruptionCheck.latestP; iexists _; iframe latestRevisionChecked
    ipureintro; decide
  icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hg⟩
  have hpos : 0 < Int.toNat sync.rwmutex.actualMaxReaders :=
    Int.lt_toNat.2 (by simpa using sync.actualMaxReaders_pos)
  obtain ⟨k, hk⟩ : ∃ k, Int.toNat sync.rwmutex.actualMaxReaders = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hk, List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hslots with ⟨Htok, -⟩
  imodintro
  iapply HΦ
  iframe Htok
  imodintro
  iintro #Hz
  unfold CorruptionCheck.checkerOk
  iexists lg
  iframe #

end proof

end EtcdGrove
end Perennial
