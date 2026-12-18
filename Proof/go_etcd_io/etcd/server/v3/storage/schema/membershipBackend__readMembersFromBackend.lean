/-
Proof of `Spec/.../schema/membershipBackend__readMembersFromBackend.lean` (mrm-noax, 2026-12-05): as
`alarmBackend.GetAllAlarms`, the read through `be.ReadTx()`: a reader slot and an open share from the pool
(`reader_RLock`), the two buckets' idle parts read as `bk`'s (`rtHeld_rbOwnIn_idleNC`, the buckets never claimed:
`rbNoClaim`), `UnsafeReadMembers` (no error), the walk of `members_removed` (each key a member id's,
`membersDecode`; the map so far the removed ids of the entries visited) and the deferred `RUnlock`, which gives
the slot back.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__readMembersFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadMembers
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.mustParseMemberIDFromBytes
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeForEach
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

set_option maxHeartbeats 2000000 in
theorem schema.membershipBackend.readMembersFromBackend.wp_proof
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hURM : schema.UnsafeReadMembers.spec (GF := GF) (hG := hG))
    (hP : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.readMembersFromBackend.spec (GF := GF) (hG := hG) := by
  intro mb lg d W Pk Pr bk hdec hm hmr
  have hmb : (membership.memberBkts : GoString → Prop) =
      fun n => n = go!"members" ∨ n = go!"members_removed" := rfl
  have hd : ∀ n, n = go!"members" → n = go!"members_removed" → False := by
    intro n h1 h2; subst h1; exact absurd h2 (by decide)
  have h1 : 1 ≤ backend.rdPoolN + backend.authRdN - 1 - 1 := by
    unfold backend.authRdN backend.rdPoolN; omega
  wp_start as ⟨#Hbe, #Hlgf, #HB, Hpool, Htt, #Hnc, HRB⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bmr, #HMR, -⟩, -⟩
  ihave #Hbmr := schema.membersRemoved_isBucket hID hName hSafe bmr $$ [$Hpkg $HMR]
  rw [hmb]
  icases (backend.rbOwnIn_split (GF := GF) d.γB (· = go!"members") (· = go!"members_removed") bk hd).1 $$ HRB
    with ⟨HRBm, HRBr⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := Bool)) as %rp Hrp
  (try wp_auto)
  wp_apply +noauto (hRT d.γB d.P W Pk Pr d.be) $$ [$Hbpkg $HB] as %rt #Hrt
  wp_auto_lc 1
  -- `tx.RLock()`: a reader slot and an open share from the pool
  iunfold backend.bkRPool at Hpool
  icases Hpool with ⟨#Hrp0, Hsh⟩
  icases (backend.bigSepL_replicate_pred _ _ h1).1 $$ Hsh with ⟨Hsh, Hb1⟩
  wp_apply (backend.reader_RLock hRL d.γB d.P W Pk d.be rt backend.rdOpen Pr)
    $$ [$Hbpkg $HB $Hrt $Hrp0 $Htt $Hlc1 $Hb1] as ⟨%rtx, %rv, Hh, Hloan, Hb1⟩
  -- the two buckets, read as `bk`'s: never claimed
  iapply fupd_wp
  imod (backend.rtHeld_rbOwnIn_idleNC d.γB d.P d.be rtx rv _ go!"members" bk (Or.inl rfl) ⟨_, hm⟩
      (schema.kb_RB d _ (by decide))) $$ [$Hh $HRBm $Hnc] with ⟨Hh, HRBm, %Hrvm⟩
  imod (backend.rtHeld_rbOwnIn_idleNC d.γB d.P d.be rtx rv _ go!"members_removed" bk (Or.inr rfl) ⟨_, hmr⟩
      (schema.kb_RB d _ (by decide))) $$ [$Hh $HRBr $Hnc] with ⟨Hh, HRBr, %Hrvr⟩
  imodintro
  icases backend.rtHeld_wf d.γB d.P d.be rtx rv $$ Hh with ⟨Hh, %Hwf⟩
  rw [backend.rtHeld_eq]
  (try wp_auto)
  -- `UnsafeReadMembers(s.lg, tx)`: no error
  wp_apply (hURM lg d.γB d.P W Pk Pr d.be rt rtx rv _ bk hm Hwf (by rw [Hrvm]; rfl) hdec)
    $$ [$Hpkg $HB $Hrt $Hh] as %mp %err ⟨%Herr, Hh, Hmr⟩
  subst Herr
  (try wp_auto)
  -- the walk of `members_removed`: the removed ids of the entries visited so far
  have hname : mvcc.membersRemovedBI.name = go!"members_removed" := rfl
  have hent : ∀ k v, (k, v) ∈ backend.rtForEach rv mvcc.membersRemovedBI →
      ((bk.lookup go!"members_removed").getD ∅).lookup k = some v := by
    intro k v h
    have h' := (schema.rtForEach_mem hmr Hwf k v).1 h
    rw [hname, Hrvr] at h'
    exact h'
  let J : Nat → IProp GF := fun i => iprop(s_ptr ↦ mb ∗ removed_ptr ↦ rp ∗
    ∃ m : GMap w64 Bool, rp ↦$ m ∗
      ⌜∀ id, m !! id = if apply.memberKey id ∈
        ((backend.rtForEach rv mvcc.membersRemovedBI).take i).map Prod.fst then some true else none⌝)
  iunfold backend.rtHeldF at Hh
  icases Hh with ⟨%nm, Hh⟩
  wp_apply (hFE d.γB d.P W Pk Pr d.be rt rtx (nm := nm) rv _ bmr mvcc.membersRemovedBI _ J (fun _ _ => iprop(False)))
    $$ [Hh s removed Hrp] as %err ⟨Hh, Hcase⟩
  · iframe Hh; iframe #
    isplitl [s removed Hrp]
    · simp only [J]
      iframe s removed
      iexists ∅
      iframe Hrp
      ipureintro; intro id; simp
    iintro !> %i %e %k %v %Hi
    obtain ⟨ek, ev⟩ := e
    have hb := hent ek ev (List.mem_of_getElem? Hi)
    obtain ⟨id, hk⟩ := hdec.2 ek ev hb
    subst hk
    wp_start as ⟨HJ, Hl, #Hk, #Hv⟩
    icases HJ with ⟨Hs, Hrc, %m, Hm, %Hdom⟩
    wp_auto
    icases backend.rdB_acc nm rtx k (apply.memberKey id) _ _ $$ [$Hk $Hl] with ⟨%dq, Hks, Hlb⟩
    ihave Hks : k ↦*{dq} types.idStr id $$ [Hks]
    · rw [show types.idStr id = apply.memberKey id from rfl]; iexact Hks
    wp_apply (hP lg k dq id) $$ [$Hpkg $Hks] as Hks
    ihave Hks : k ↦*{dq} apply.memberKey id $$ [Hks]
    · rw [show apply.memberKey id = types.idStr id from rfl]; iexact Hks
    ihave Hl := Hlb $$ Hks
    (try wp_auto)
    wp_apply wp_mapInsert $$ Hm as Hm
    (try wp_auto)
    iapply HΦ
    iframe Hl
    ileft
    isplitr
    · ipureintro; rfl
    simp only [J]
    iframe Hs Hrc
    iexists _
    iframe Hm
    ipureintro
    have ht : (backend.rtForEach rv mvcc.membersRemovedBI).take (i + 1) =
        (backend.rtForEach rv mvcc.membersRemovedBI).take i ++ [(apply.memberKey id, ev)] := by
      rw [List.take_add_one, Hi]; rfl
    intro j
    simp only [ht, List.map_append, List.mem_append]
    by_cases hj : j = id
    · subst hj
      show (m.insert j _) !! j = _
      rw [GMap.lookup_insert]
      simp
    · show (m.insert id _) !! j = _
      rw [GMap.lookup_insert_ne _ _ (Ne.symm hj), Hdom j]
      have : apply.memberKey j ≠ apply.memberKey id := fun h => hj (apply.memberKey_inj _ _ h)
      simp [this]
  icases Hcase with (⟨%Herr, HJ⟩ | ⟨%i, -, Hf⟩)
  rotate_left
  · iexfalso; iexact Hf
  subst Herr
  simp only [J]
  icases HJ with ⟨Hs, Hrc, %m, Hm, %Hdom⟩
  have hmeq : m = (membership.membersOfBk bk).2 := by
    apply GMap.map_eq
    intro id
    show m !! id = (if (((bk.lookup go!"members_removed").getD ∅).lookup (apply.memberKey id)).isSome
      then some true else none)
    rw [Hdom id, List.take_length]
    cases hl : ((bk.lookup go!"members_removed").getD ∅).lookup (apply.memberKey id) with
    | none =>
      have : apply.memberKey id ∉ (backend.rtForEach rv mvcc.membersRemovedBI).map Prod.fst := by
        simp only [List.mem_map, not_exists, not_and]
        rintro ⟨k, w⟩ hkw hkeq
        simp only at hkeq
        subst hkeq
        rw [hent _ w hkw] at hl
        cases hl
      simp [this]
    | some w =>
      have : apply.memberKey id ∈ (backend.rtForEach rv mvcc.membersRemovedBI).map Prod.fst := by
        refine List.mem_map.2 ⟨(apply.memberKey id, w), ?_, rfl⟩
        have h' : (backend.rvBkt d.P rv mvcc.membersRemovedBI.name).lookup (apply.memberKey id) = some w := by
          rw [hname, Hrvr]; exact hl
        exact (schema.rtForEach_mem hmr Hwf _ _).2 h'
      simp [this]
  subst hmeq
  wp_auto
  ihave Hh := backend.rtHeldF_intro _ _ _ rtx rv _ $$ Hh
  rw [← backend.rtHeld_eq]
  wp_apply (backend.reader_RUnlock hRU d.γB d.P W Pk d.be rt rtx rv Pr) $$ [$Hbpkg $HB $Hrt $Hh $Hloan] as Htt
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; rfl
  isplitl [Hsh Hb1]
  · iunfold backend.bkRPool
    iframe Hrp0
    iapply (backend.bigSepL_replicate_pred _ _ h1).2
    iframe
  iframe Htt Hmr Hm
  iapply (backend.rbOwnIn_split (GF := GF) d.γB (· = go!"members") (· = go!"members_removed") bk hd).2
  iframe

end proof

end EtcdGrove
end Perennial
