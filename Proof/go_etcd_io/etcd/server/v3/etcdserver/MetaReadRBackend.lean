/-
**W68 real-backend proofs for C12's reads (`MetaReadR` + `buildConfStateFromV3store`)** (I-B, I-CU;
#92 7658242303). Lean-first side module (no existing spec edited).

1. `rt_metaRangeR`: on any held shared read transaction `readTx` whose `RView` agrees with `D` at
   `schema.raftTermKeyBytes`, proves `metaRangeSpecR` (`MetaReadR.lean`) pinned to
   `ViewR := fun x => ⌜x = metaRaftTermOf D⌝`, handling `none`, 16-byte values (`u64Be_beToU64`),
   and non-16-byte values without any well-formedness assumption on `D`.
2. `schema.membershipBackend.readMembersFromBackend.wp_proofSlot`, `schema.membershipBackend.MustReadMembersFromBackend.wp_proofSlot`, and
   `buildConfStateFromV3store.wp_proofSlot`: proves `buildConfStateFromV3store(lg, be)` directly over a
   **single reader slot** `metaSlot d.γB d.P d.be` (`rdTok ∗ bOpen rdOpen`), `rbOwnIn`, and
   `rbClaimToks` (returned intact), eliminating BOTH the `threadTok` / `bkRPool` requirement and
   the `rbNoClaim` requirement during `catchUpWithBackend` (which runs before `cluster.Finalize`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR
-- (robust-int round 2: the callees' specs and defs, not their proof modules; `membersRead_persist` is in a defs module)
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__readMembersFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadMembers
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.mustParseMemberIDFromBytes
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeForEach
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MembersReadPersist

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.raft.v3

/-! ### Part 1: `metaRangeSpecR` for `schema.raftTermKeyBytes` on a held `readTx` -/

section raftTermRead
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **The held shared read transaction's read of `consistentIndexRaftTerm`** (I-CU, W68):
whenever the reader's view `rv` holds `dget D schema.metaName schema.raftTermKeyBytes` at
`raftTermKeyBytes`, `UnsafeRange` satisfies `metaRangeSpecR` at `ViewR := fun x => ⌜x = metaRaftTermOf D⌝`,
under `rtTok ∗ Frame`. -/
theorem rt_metaRangeR (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γB : BNames) (P : BParams) (hci : ciKeys P) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (D : backend.Data) (Frame : IProp GF)
    (hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpecR
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        (fun x => iprop(⌜x = metaRaftTermOf D⌝))
        iprop(mvcc.rtTok γB P b rtx nm rv qo ∗ Frame) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpecR
  iintro %bk %key %Φ #HM #Hkey ⟨Ht, HFr⟩ HΦ
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (mvcc.rtUR_held hUR γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil
      go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes [] DFrac.discard DFrac.discard (W64 0) (by simp)
      (Or.inl (by simp [rangeLimit])) hci.1 Pr)
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes (W64 0) hci.1 HrW]
  cases hvo : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes with
  | none =>
    dsimp only
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    have hmr : metaRaftTermOf D = none := by
      unfold metaRaftTermOf; rw [← hv, hvo]
    iapply HΦ $$ %none %ks %vs
    · ipureintro; exact hmr.symm
    isplitr [Hh Ho HFr]
    · unfold metaValsR; ileft; iexact Hv
    · iunfold mvcc.rtTok; iframe Hh Ho HFr
  | some v =>
    dsimp only
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    by_cases h16 : v.length = 16
    · have hlen1 : (v.take 8).length = 8 := by simp [List.length_take, h16]
      have hlen2 : (v.drop 8).length = 8 := by simp [List.length_drop, h16]
      have hinv : ∀ bs : List w8, bs.length = 8 → u64Be (beToU64 bs) = bs := fun bs hbs => by
        unfold u64Be beToU64
        rw [leToU64_le _ (by simp [hbs]), List.reverse_reverse]
      have hv_eq : u64Be (beToU64 (v.take 8)) ++ u64Be (beToU64 (v.drop 8)) = v := by
        rw [hinv (v.take 8) hlen1, hinv (v.drop 8) hlen2, List.take_append_drop]
      have hmr : metaRaftTermOf D = some (beToU64 (v.take 8), beToU64 (v.drop 8)) := by
        simp only [metaRaftTermOf, ← hv, hvo, h16, ↓reduceIte]
      iapply HΦ $$ %(some (beToU64 (v.take 8), beToU64 (v.drop 8))) %ks %vs
      · ipureintro; exact hmr.symm
      isplitr [Hh Ho HFr]
      · unfold metaValsR
        iexists vsl
        iframe Hv
        iintro !> ⟨Ht, HFr⟩
        iunfold mvcc.rtTok at Ht
        icases Ht with ⟨Hh, Ho⟩
        icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
        iexists dq
        rw [hv_eq]
        iframe Hs
        iintro Hs
        icases Hcl $$ Hs with ⟨Hh, Ho⟩
        iunfold mvcc.rtTok
        iframe Hh Ho HFr
      · iunfold mvcc.rtTok; iframe Hh Ho HFr
    · have hmr : metaRaftTermOf D = none := by
        simp only [metaRaftTermOf, ← hv, hvo, h16, ↓reduceIte]
      iapply HΦ $$ %none %ks %vs
      · ipureintro; exact hmr.symm
      isplitr [Hh Ho HFr]
      · unfold metaValsR
        iright
        iexists vsl
        iframe Hv
        iintro !> ⟨Ht, HFr⟩
        iunfold mvcc.rtTok at Ht
        icases Ht with ⟨Hh, Ho⟩
        icases rtHeldN_read γB P b rtx rv qo vsl v $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hcl⟩
        iexists dq, v
        isplitr; · ipureintro; exact h16
        iframe Hs
        iintro Hs
        icases Hcl $$ Hs with ⟨Hh, Ho⟩
        iunfold mvcc.rtTok
        iframe Hh Ho HFr
      · iunfold mvcc.rtTok; iframe Hh Ho HFr

end raftTermRead

/-! ### Part 2: `buildConfStateFromV3store` over one `metaSlot` (no `threadTok`, no `bkRPool`) -/

section bcsSlot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 2000000 in
/-- **`readMembersFromBackend` over a single reader slot** (I-B, I-CU, W68):
replaces `bkRPool ∗ threadTok ∗ rbNoClaim` with `rdTok ∗ bOpen qo ∗ rbClaimToks`, returning ALL of
them intact. Uses `readTx.RLock` / `RUnlock` directly and `rtHeldN_rbOwnIn_idle`. -/
theorem schema.membershipBackend.readMembersFromBackend.wp_proofSlot
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hURM : schema.UnsafeReadMembers.spec (GF := GF) (hG := hG))
    (hP : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        schema.mbF go!"be" mb ↦□ (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface) ∗
        schema.mbF go!"lg" mb ↦□ lg ∗
        backend.isBackend d.γB d.P W Pk d.be Pr ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk }}
      (App (Val (mb @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty
        @!! go!"readMembersFromBackend")) (Val #()))
    {{ (mp rp : Loc) (err : GoInterface), RET (PairV (PairV #mp #rp) #err);
        ⌜err = GoInterface.nil⌝ ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk ∗
        membership.membersReadT mp bk ∗
        rp ↦$ (membership.membersOfBk bk).2 }} := by
  have hmb : (membership.memberBkts : GoString → Prop) =
      fun n => n = go!"members" ∨ n = go!"members_removed" := rfl
  have hd : ∀ n, n = go!"members" → n = go!"members_removed" → False := by
    intro n h1 h2; subst h1; exact absurd h2 (by decide)
  wp_start as ⟨#Hbe, #Hlgf, #HB, Hrd, Ho, Hcl, HRB⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bmr, #HMR, -⟩, -⟩
  ihave #Hbmr := schema.membersRemoved_isBucket hID hName hSafe bmr $$ [$Hpkg $HMR]
  rw [hmb]
  icases (backend.rbOwnIn_split (GF := GF) d.γB (· = go!"members") (· = go!"members_removed") bk hd).1 $$ HRB
    with ⟨HRBm, HRBr⟩
  icases (backend.rbClaimToks_split (GF := GF) d.γB d.P (· = go!"members") (· = go!"members_removed") hd).1 $$ Hcl
    with ⟨Hclm, Hclr⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := Bool)) as %rp Hrp
  (try wp_auto)
  wp_apply +noauto (hRT d.γB d.P W Pk Pr d.be) $$ [$Hbpkg $HB] as %rt #Hrt
  wp_auto
  -- `tx.RLock()` directly with the single reader slot `Hrd ∗ Ho` (no `rdPool`, no `threadTok`!)
  wp_apply (hRL d.γB d.P W Pk Pr d.be rt qo) $$ [$Hbpkg $HB $Hrt $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold backend.rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  -- Both membership buckets read as `bk`'s via `rtHeldN_rbOwnIn_idle` (returns `Hclm`/`Hclr` intact!)
  iapply fupd_wp
  imod (backend.rtHeldN_rbOwnIn_idle d.γB d.P d.be rtx rv go!"members" bk ⟨_, hm⟩
      (schema.kb_RB d _ (by decide)) ⊤ CoPset.subseteq_top) $$ [$Hh $HRBm $Hclm] with ⟨Hh, HRBm, Hclm, %Hrvm⟩
  imod (backend.rtHeldN_rbOwnIn_idle d.γB d.P d.be rtx rv go!"members_removed" bk ⟨_, hmr⟩
      (schema.kb_RB d _ (by decide)) ⊤ CoPset.subseteq_top) $$ [$Hh $HRBr $Hclr] with ⟨Hh, HRBr, Hclr, %Hrvr⟩
  imodintro
  icases backend.rtHeldN_wf d.γB d.P d.be rtx rv $$ Hh with ⟨Hh, %Hwf⟩
  ihave Hh := backend.rtHeld_intro d.γB d.P d.be rtx rv $$ Hh
  rw [backend.rtHeld_eq]
  (try wp_auto)
  -- `UnsafeReadMembers(s.lg, tx)`: no error
  wp_apply (hURM lg d.γB d.P W Pk Pr d.be rt rtx rv _ bk hm Hwf (by rw [Hrvm]; rfl) hdec)
    $$ [$Hpkg $HB $Hrt $Hh] as %mp %err ⟨%Herr, Hh, Hmr⟩
  subst Herr
  (try wp_auto)
  -- Walk `members_removed`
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
  rw [← backend.rtHeldN_eq]
  ihave Hh := backend.rtHeld_intro d.γB d.P d.be rtx rv $$ Hh
  wp_apply (hRU d.γB d.P W Pk Pr d.be rt rtx rv) $$ [$Hbpkg $HB $Hrt $Hh] as Hrd
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iframe Hrd Ho Hmr Hm
  isplitl [Hclm Hclr]
  · iapply (backend.rbClaimToks_split (GF := GF) d.γB d.P (· = go!"members") (· = go!"members_removed") hd).2
    iframe Hclm Hclr
  · iapply (backend.rbOwnIn_split (GF := GF) d.γB (· = go!"members") (· = go!"members_removed") bk hd).2
    iframe HRBm HRBr

/-- **`MustReadMembersFromBackend` over a single reader slot** (I-B, I-CU, W68). -/
theorem schema.membershipBackend.MustReadMembersFromBackend.wp_proofSlot
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hURM : schema.UnsafeReadMembers.spec (GF := GF) (hG := hG))
    (hP : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        schema.mbF go!"be" mb ↦□ (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface) ∗
        schema.mbF go!"lg" mb ↦□ lg ∗ ⌜lg ≠ null⌝ ∗
        backend.isBackend d.γB d.P W Pk d.be Pr ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk }}
      (App (Val (mb @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty
        @!! go!"MustReadMembersFromBackend")) (Val #()))
    {{ (mp rp : Loc), RET (PairV #mp #rp);
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk ∗
        membership.membersReadT mp bk ∗
        rp ↦$ (membership.membersOfBk bk).2 }} := by
  wp_start as ⟨#Hbe, #Hlgf, %Hlg, #HB, Hrd, Ho, Hcl, HRB⟩
  wp_auto
  wp_apply (schema.membershipBackend.readMembersFromBackend.wp_proofSlot hRT hRL hRU hFE hURM hP hID hName hSafe
      mb lg d W Pk qo bk hdec hm hmr Pr) $$ [Hrd Ho Hcl HRB]
    as %mp %rp %err ⟨%Herr, Hrd, Ho, Hcl, HRB, Hmr, Hrm⟩
  · iframe Hrd Ho Hcl HRB; iframe #
  subst Herr
  wp_auto
  iapply HΦ
  iframe Hrd Ho Hcl HRB Hmr
  simp only [membership.membersOfBk, membership.membersOf] at *
  iexact Hrm

/-- **`buildConfStateFromV3store(lg, be)` over a single reader slot** (I-B, I-CU, W68):
matches `Robust.bcsBuild.law`'s exact postcondition (`v3ConfStateIs D c`, fresh `Voters'`/`Learners'`
slices, other fields zero), requiring ONLY `rdTok ∗ bOpen qo ∗ rbClaimToks ∗ rbOwnIn` (NO `threadTok`,
NO `bkRPool`, NO `rbNoClaim` consumption!). -/
theorem buildConfStateFromV3store.wp_proofSlot
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hURM : schema.UnsafeReadMembers.spec (GF := GF) (hG := hG))
    (hP : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (D : backend.Data) (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk)
    (hDm : (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗
        backend.isBackend d.γB d.P W Pk d.be Pr ∗
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store)) (Val #lg))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface)))
    {{ (cs : raftpb.ConfState), RET #cs;
        backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts ∗
        backend.rbOwnIn d.γB membership.memberBkts bk ∗
        ∃ c : ConfStateM,
          ⌜v3ConfStateIs D c ∧ cs = { (zero_val raftpb.ConfState) with
            Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
          cs.Voters' ↦* c.Voters' ∗ cs.Learners' ↦* c.Learners' }} := by
  wp_start as ⟨%hlg, #HB, Hrd, Ho, Hcl, Hrb⟩
  ihave #Psch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hNMB as %mbl ⟨#Hmblg, #Hmblb⟩
  (try wp_auto)
  wp_apply (schema.membershipBackend.MustReadMembersFromBackend.wp_proofSlot hRT hRL hRU hFE hURM hP hID hName hSafe
      mbl lg d W Pk qo bk hdec hm hmr Pr) $$ [Hrd Ho Hcl Hrb] as %mp %rp ⟨Hrd, Ho, Hcl, Hrb, Hmr, -⟩
  · iframe #; iframe; ipureintro; exact hlg
  ihave Hmr := membership.membersReadT_read mp bk $$ Hmr
  imod membersRead_persist mp bk $$ Hmr with ⟨%ml, Hmp, %hdom, #Hmembers⟩
  (try wp_auto)
  wp_apply confStateFromMembers.wp_proof mp ml (DFrac.own 1) id (membership.learnerOfBk bk)
    $$ [$Hmp $Hmembers] as %cs ⟨-, %keys, %hk, Hv, Hl⟩
  obtain ⟨hkeys, hnodup, hshape⟩ := hk
  (try wp_auto)
  iapply HΦ
  iframe Hrd Ho Hcl Hrb
  iexists ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
    (keys.filter (membership.learnerOfBk bk)) [] [] false
  isimp only [List.map_id] at Hv Hl
  iframe Hv Hl
  ipureintro
  refine ⟨v3ConfStateIs_of_keys D bk hdec hDm keys (fun k => (hkeys k).trans (by rw [hdom k])) hnodup, hshape⟩

end bcsSlot

end EtcdGrove
end Perennial
