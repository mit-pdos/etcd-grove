/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/snapshotmeta/ReadMembers.lean` (mrm-noax, 2026-12-05):
`make(map)`, then `readTx.UnsafeForEach` over `members` with the invariant "the map holds a whole record per key
of the entries visited so far" (the walk visits the readers' bucket, `schema.rtForEach_mem`, which is `bk`'s); per
entry `MustParseMemberID` of the key (a member id's hex: `membersDecode`), `json.Unmarshal(v, &m)` into the fresh
`&Member{ID: memberID}` (`encoding.json.UnmarshalMemberPtrPtr`: `memDecodeT` of `memberEncB` succeeds,
`memDecodeT_encB`, and the value is an object, not `null`), and the map insert. No entry errs, so no error.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.ReadMembers
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.MustParseMemberID
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeForEach
public import Spec.encoding.json.UnmarshalMemberPtrPtr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberRT
public import Proof.encoding.json.ElemsScan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- **An entry of the `members` bucket as the apply thread writes it**: its key is a member id's, and its value
decodes from `Member{ID: id}` without error to a state of that id, and is not `null`. -/
theorem membership.membersDecode_entry [GooseExts] (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk) (k v : GoString)
    (h : ((bk.lookup go!"members").getD ∅).lookup k = some v) :
    ∃ (id : w64) (st : membership.MemSt), k = apply.memberKey id ∧
      membership.memDecodeT ⟨id, [], false, [], [], true⟩ v = some st ∧ st.m.id = id ∧
      _root_.Perennial.encoding.json.isNullB v = false := by
  obtain ⟨mm, rfl, rfl⟩ := hdec.1 k v h
  refine ⟨mm.id, membership.encSt mm.peerNil mm, rfl, membership.memDecodeT_encB _ _ _, rfl, ?_⟩
  unfold apply.memberEnc
  rw [membership.memberEncB_split]
  exact _root_.Perennial.encoding.json.isNullB_brace _

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [snap_sem : go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
set_option maxHeartbeats 1000000 in
theorem snapshotmeta.ReadMembers.wp_proof
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hP : snapshotmeta.MustParseMemberID.spec (GF := GF) (hG := hG))
    (hU : encoding.json.UnmarshalMemberPtrPtr.spec (GF := GF) (hG := hG)) :
    snapshotmeta.ReadMembers.spec (GF := GF) (hG := hG) := by
  intro lg γ P W Pk Pr b rt rtx rv p bkt bk hhas hwf hrv hdec
  wp_start as ⟨#HB, #Hrt, Hh, #Hbk⟩
  iunfold backend.rtHeldF at Hh
  icases Hh with ⟨%nm, Hh⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hjpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %mp Hmp
  (try wp_auto)
  -- the walk of `members`, the records of the entries visited so far in the map
  have hname : mvcc.membersBI.name = go!"members" := rfl
  have hent : ∀ k v, (k, v) ∈ backend.rtForEach rv mvcc.membersBI →
      ((bk.lookup go!"members").getD ∅).lookup k = some v := by
    intro k v h
    have h' := (schema.rtForEach_mem hhas hwf k v).1 h
    rw [hname, hrv] at h'
    exact h'
  let I : Nat → IProp GF := fun i => iprop(lg_ptr ↦ lg ∗ members_ptr ↦ mp ∗
    ∃ ml : GMap w64 Loc, mp ↦$ ml ∗
      ⌜∀ id, (ml !! id).isSome =
        decide (apply.memberKey id ∈ ((backend.rtForEach rv mvcc.membersBI).take i).map Prod.fst)⌝ ∗
      [∗map] id ↦ l ∈ ml, ∃ (v : GoString) (st : membership.MemSt),
        ⌜((bk.lookup go!"members").getD ∅).lookup (apply.memberKey id) = some v ∧
          membership.memDecodeT ⟨id, [], false, [], [], true⟩ v = some st ∧ st.m.id = id⌝ ∗
        membership.memDecPostT l st)
  wp_apply (hFE γ P W Pk Pr b rt rtx (nm := nm) rv p bkt mvcc.membersBI _ I (fun _ _ => iprop(False)))
    $$ [Hh lg members Hmp] as %err ⟨Hh, Hcase⟩
  · iframe Hh; iframe #
    isplitl [lg members Hmp]
    · simp only [I]
      iframe lg members
      iexists ∅
      iframe Hmp
      isplitr
      · ipureintro; intro id; simp
      · iapply BigSepM.bigSepM_empty.2; iempintro
    iintro !> %i %e %k %v %Hi
    obtain ⟨ek, ev⟩ := e
    have hb := hent ek ev (List.mem_of_getElem? Hi)
    obtain ⟨id, st, hk, hst, hsid, hnull⟩ := membership.membersDecode_entry bk hdec ek ev hb
    subst hk
    wp_start as ⟨HI, Hl, #Hk, #Hv⟩
    icases HI with ⟨Hlg, Hmc, %ml, Hml, %Hdom, Hrecs⟩
    wp_auto
    icases backend.rdB_acc nm rtx k (apply.memberKey id) p _ $$ [$Hk $Hl] with ⟨%dq, Hks, Hlb⟩
    ihave Hks : k ↦*{dq} types.idStr id $$ [Hks]
    · rw [show types.idStr id = apply.memberKey id from rfl]; iexact Hks
    wp_apply (hP lg k dq id) $$ [$Hpkg $Hks] as Hks
    ihave Hks : k ↦*{dq} apply.memberKey id $$ [Hks]
    · rw [show apply.memberKey id = types.idStr id from rfl]; iexact Hks
    ihave Hl := Hlb $$ Hks
    (try wp_auto)
    icases backend.rdB_acc nm rtx v ev p _ $$ [$Hv $Hl] with ⟨%dqv, Hvs, Hlb⟩
    irename «$r0» => Hr0
    wp_apply (hU v dqv ev m_ptr «$r0_ptr» ⟨id, zeroValDef, zeroValDef⟩ st rfl rfl hst hnull)
      $$ [$Hvs m Hr0]
      as %err ⟨%Herr, Hvs, m, Hpost⟩
    · iframe m
      iexact Hr0
    ihave Hl := Hlb $$ Hvs
    subst Herr
    wp_auto
    wp_apply wp_mapInsert $$ Hml as Hml
    (try wp_auto)
    iapply HΦ
    iframe Hl
    ileft
    isplitr
    · ipureintro; rfl
    simp only [I]
    iframe Hlg Hmc
    iexists _
    iframe Hml
    have ht : (backend.rtForEach rv mvcc.membersBI).take (i + 1) =
        (backend.rtForEach rv mvcc.membersBI).take i ++ [(apply.memberKey id, ev)] := by
      rw [List.take_add_one, Hi]; rfl
    isplitr
    · ipureintro
      intro j
      simp only [ht, List.map_append, List.mem_append]
      by_cases hj : j = id
      · subst hj
        show ((ml.insert j _) !! j).isSome = _
        rw [GMap.lookup_insert]
        simp
      · show ((ml.insert id _) !! j).isSome = _
        rw [GMap.lookup_insert_ne _ _ (Ne.symm hj), Hdom j]
        have : apply.memberKey j ≠ apply.memberKey id := fun h => hj (apply.memberKey_inj _ _ h)
        simp [this]
    iapply (BigSepM.bigSepM_insert_elim (PROP := IProp GF)) $$ [Hpost] [Hrecs]
    · iexists ev, st
      iframe Hpost
      ipureintro; exact ⟨hb, hst, hsid⟩
    · iexact Hrecs
  icases Hcase with (⟨%Herr, HI⟩ | ⟨%i, -, Hf⟩)
  · subst Herr
    simp only [I]
    icases HI with ⟨Hlg, Hmc, %ml, Hml, %Hdom, Hrecs⟩
    wp_auto
    ihave Hh := backend.rtHeldF_intro _ _ b rtx rv _ $$ Hh
    iapply HΦ
    iframe Hh
    isplitr
    · ipureintro; rfl
    iunfold membership.membersReadT
    iexists ml
    iframe Hml Hrecs
    ipureintro
    refine ⟨fun id => ?_, fun id v h => ?_⟩
    · rw [Hdom id, List.take_length]
      cases hl : ((bk.lookup go!"members").getD ∅).lookup (apply.memberKey id) with
      | none =>
        simp only [Option.isSome_none, decide_eq_false_iff_not, List.mem_map]
        rintro ⟨⟨k, w⟩, hm, hkeq⟩
        simp only at hkeq
        subst hkeq
        rw [hent _ w hm] at hl
        cases hl
      | some w =>
        simp only [Option.isSome_some, decide_eq_true_eq, List.mem_map]
        refine ⟨(apply.memberKey id, w), ?_, rfl⟩
        have h' : (backend.rvBkt P rv mvcc.membersBI.name).lookup (apply.memberKey id) = some w := by
          rw [hname, hrv]; exact hl
        exact (schema.rtForEach_mem hhas hwf _ _).2 h'
    · obtain ⟨id', st, hk, hst, -, -⟩ := membership.membersDecode_entry bk hdec _ v h
      obtain rfl := apply.memberKey_inj _ _ hk
      rw [hst]; rfl
  · iexfalso; iexact Hf

end proof

end EtcdGrove
end Perennial
