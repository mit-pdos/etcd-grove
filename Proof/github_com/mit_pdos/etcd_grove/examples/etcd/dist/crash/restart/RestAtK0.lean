/-
**The apply thread's rest rows at a restart from any recovered prefix** (k0, ledger `c365634be0`; change 1 of the restart
core, ledger `581865c880`): the forms at any `k0` of the restart's rest-row lemmas, which on `lean` take
`boot.length ≤ k0` (a restart past the boot log). Invariant I-R: the apply thread's in-memory members are the members
bucket's at recovery, the first `k0` boot members', plus what the applied log adds (`restModelAt`'s fold).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-R) **The buckets of the recovered prefix's model are the full boot's** when the start is past the boot log, or
when the log holds conf entries only (a restart inside the bootstrap batch: the image's log is a prefix of the boot
log, every entry a conf change, `srvBootLogOk`): `restModelAt_full`, `restModelAt_bk_conf`. -/
theorem restModelAt_bk_of (c0 : w64) (b : List EntryM) (k : Nat) (L : List EntryModel)
    (h : b.length ≤ k ∨ ∀ m ∈ L, m.typ ≠ W32 0) : (restModelAt c0 b k L).bk = (restModel c0 b L).bk := by
  rcases h with h | h
  · rw [restModelAt_full _ _ _ _ h]
  · exact restModelAt_bk_conf _ _ _ _ h

open backend in
def restartKit (secured : Bool) (M : auth.AuthMode) (γB : BNames) (r : Data) : IProp GF :=
  if secured then iprop(rbOwnIn γB (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) r ∗
    rbCell true γB mvcc.leaseName r)
  else rbOwnIn γB (kitSet M) r

open backend in
theorem restartKit_rest (secured : Bool) (M : auth.AuthMode) (γB : BNames) (r : Data) :
    restartKit (GF := GF) secured M γB r ⊢
      rbOwnIn γB membership.clusterBkts r ∗ srvRestPart secured M γB r := by
  cases secured with
  | false => exact rbOwnIn_kit_rest M γB r
  | true => exact rbOwnIn_kit_rest_protected M γB r

open backend in
/-- (I-R; `srvRestM_restart` at any `k0`) **The apply thread's rest buckets at a restart from the recovered prefix**:
as `srvRestM_restart`, with the cluster's members at the recovered prefix's model (`restModelAt c0 boot k0 A`) and the
image's buckets (`bkRestAtNAL`, stated at the full boot's model) carried over when the start is past the boot log or
the log holds conf entries only (`restModelAt_bk_of`). -/
theorem srvRestM_restartAtFor (secured : Bool) (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (D : Data)
    (d : mvcc.KBReal) (M : auth.AuthMode) (cl : Loc) (H : apply.RestM → IProp GF)
    (c0 : w64) (boot : List EntryM)
    (hRO : E.RO = srvRestOwnAtH secured M d.γB cl H) (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = c0)
    (hboot : γr.raft.raft.boot = boot)
    (hk : boot.length ≤ k0 ∨ ∀ m ∈ A, m.typ ≠ W32 0)
    (HbkR : bkRestAtNAL E.mt (appliedTableM γr A) γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A) D)
    (hng : E.lg = false → (appliedTableM γr A).ids = []) :
    restartKit secured M d.γB
        (((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
          authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm" (alarmBk (kvAlarms c0 A)))) ∗
      (membership.clusterMem cl (restModelAt c0 boot k0 A).mem ∗
        membership.clusterVerTie cl (restModelAt c0 boot k0 A).bk) ∗
      (∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 A))⌝ -∗ H r) ∗
      apply.ltHalf E (appliedTableM γr A).ids ∗ srvGrantIf E ∗ srvReqsIf E (appliedTableM γr A) ∗
      (∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝) ⊢ srvRestMB E γr k0 A := by
  obtain ⟨f, hf, hb⟩ := HbkR
  have hT : srvIds E (appliedTableM γr A).ids = (appliedTableM γr A).ids := by
    unfold srvIds; cases h : E.lg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hng h).symm
    · rfl
  iintro ⟨Hrb, ⟨Hmem, Hvt⟩, HH, HL, #HG, #HQ, ⟨%U, HU, %HU⟩⟩
  iapply srvRestMB_close
  iexists f
  rw [hT]
  isplitr
  · ipureintro; intro _; exact hf
  rw [hpre, List.nil_append] at hb ⊢
  rw [hc0, hboot] at hb ⊢
  -- the buckets of the prefix's model are the full boot's (`restModelAt_bk_of`)
  have hbk0 := restLeasesWith_bk_congr f (appliedTableM γr A).ids _ _ (restModelAt_bk_of c0 boot k0 A hk)
  have hb' : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n →
      D.lookup n = (apply.restLeasesWith f (appliedTableM γr A).ids (restModel c0 (boot.take k0) A)).bk.lookup n := by
    intro n hn ha
    rw [hb n hn ha, ← hbk0]
    rfl
  rw [restModelAt_eq_take]
  iframe HL HG HQ
  isplitl [Hrb Hmem Hvt HH]
  · rw [hRO]
    unfold srvRestOwnAtH srvRestOwnAt
    isplitr [HH]
    rotate_left
    · iapply HH
      ipureintro
      rw [restLeasesWith_lookup_other _ _ _ _ (by decide), restModel_alarm]
    icases restartKit_rest secured M d.γB _ $$ Hrb with ⟨Hc, Hp⟩
    rw [apply.restLeasesWith_mem]
    iframe Hmem
    ihave Hvt := membership.clusterVerTie_mono cl (apply.clusterVerIn_restLeasesWith f _ _).2 $$ Hvt
    iframe Hvt
    have hbk := restartBk_eqNA d D c0 (boot.take k0) A f (appliedTableM γr A).ids hb'
    isplitl [Hc]
    · iapply (rbOwnIn_congr d.γB _ _ _ (fun n _ => hbk n)).1 $$ Hc
    isplitl [Hp]
    · iapply (srvRestPart_congr secured M d.γB _ _ (fun n _ => hbk n)).1 $$ Hp
    ipureintro
    exact ⟨restModel_memIdOk' _ _ _,
      restPresent_restLeasesWith _ _ _ (restPresent_restModel _ _ _)⟩
  iunfold srvEver
  iexists U
  iframe HU
  ipureintro; exact HU

open backend in
theorem srvRestM_restartAt (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (D : Data)
    (d : mvcc.KBReal) (M : auth.AuthMode) (cl : Loc) (H : apply.RestM → IProp GF)
    (c0 : w64) (boot : List EntryM)
    (hRO : E.RO = srvRestOwnH M d.γB cl H) (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = c0)
    (hboot : γr.raft.raft.boot = boot)
    (hk : boot.length ≤ k0 ∨ ∀ m ∈ A, m.typ ≠ W32 0)
    (HbkR : bkRestAtNAL E.mt (appliedTableM γr A) γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A) D)
    (hng : E.lg = false → (appliedTableM γr A).ids = []) :
    rbOwnIn d.γB (kitSet M)
        (((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
          authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm" (alarmBk (kvAlarms c0 A)))) ∗
      (membership.clusterMem cl (restModelAt c0 boot k0 A).mem ∗
        membership.clusterVerTie cl (restModelAt c0 boot k0 A).bk) ∗
      (∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 A))⌝ -∗ H r) ∗
      apply.ltHalf E (appliedTableM γr A).ids ∗ srvGrantIf E ∗ srvReqsIf E (appliedTableM γr A) ∗
      (∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝) ⊢ srvRestMB E γr k0 A :=
  srvRestM_restartAtFor false E γr A D d M cl H c0 boot hRO hpre hc0 hboot hk HbkR hng

end lemmas

end EtcdGrove
end Perennial
