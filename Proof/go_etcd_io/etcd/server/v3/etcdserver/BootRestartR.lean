/-
**`bootstrap`'s `haveWAL` branch: the leaves** (bootstrap restart S5, 2026-12-03, sixth session; GitHub #34's
restart plan, `notes/bootstrap-restart-s5.md`). Lean-first. A defs module: the lemmas the core proof of the
restart branch (`bootstrapRestartBranch.lean`) assembles `bootOkR` with.

- `walFilesRT_walFilesSnapT`: the files nothing purged, maybe torn, at `σ`'s base pair (the newest valid pair
  when not torn), what `bootstrapWALFromSnapshot` takes after `IsDirWriteable` gave the files back maybe torn;
- `v3ConfStateIs_of_keys` (pure): the conf state `buildConfStateFromV3store` returns is `v3ConfStateIs` of a data
  whose `members` bucket is the backend's, when the membership buckets decode (`membersDecode`), through the
  `membership.membersOf_decode_holds` (until 2026-12-04 a trust-boundary axiom); `membersDecode_of_image`: an image's buckets decode;
- `csOwn_of_struct`: the conf state's fresh cell (`cs := buildConfStateFromV3store(...)`, `&cs`) owned;
- `bootBackendRowsRAt`, `bootOkR_of_parts`: `bootstrapBackend`'s rows with the raft-term mirror at any term (the
  restart's after `bootstrapWALFromSnapshot`'s `SetRaftTerm`), and the parts joined into `bootOkR`, with the new
  storage registered at a key absent from the registry (the key-freshness premise: the crash contract's `M = ∅`
  meets it, the graceful one will with AR-10's witness).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberRoundTrip
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- Distinct images, distinct elements (`List.Nodup.map_on`'s converse). -/
theorem bootR_inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') h.1
    · exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') h.1
    · exact bootR_inj_of_nodup_map h.2 ha' hb' hab

/-- Injective on the list, distinct images (`List.Nodup.map_on`). -/
theorem bootR_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hf, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, bootR_nodup_map_on (fun a ha b hb =>
      hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hnd.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx
    have := hf y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyx
    subst this
    exact hnd.1 hy

/-- `attach` keeps distinctness. -/
theorem bootR_nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => h.1 (List.mem_map_of_mem hx), bootR_nodup_of_map h.2⟩

theorem bootR_nodup_attach {α : Type} {l : List α} (h : l.Nodup) : l.attach.Nodup := by
  have : l.attach.map Subtype.val = l := by simp
  exact bootR_nodup_of_map (f := Subtype.val) (by rw [this]; exact h)

/-- **A decoding `members` bucket is some members' records, of distinct ids** (the list of the decoded members,
one per key: `memberKey` is injective). -/
theorem bootR_members_list (bm : backend.BktData)
    (hm : ∀ k v, bm.lookup k = some v → ∃ mm : apply.MemberM, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm) :
    ∃ ms : List apply.MemberM,
      (∀ k v, bm.lookup k = some v ↔ ∃ mm ∈ ms, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm) ∧
      (ms.map (·.id)).Nodup := by
  classical
  have hspec : ∀ p ∈ bm.toList, ∃ mm : apply.MemberM,
      p.1 = apply.memberKey mm.id ∧ p.2 = apply.memberEnc mm :=
    fun p hp => hm p.1 p.2 ((GMap.mem_toList bm p.1 p.2).1 hp)
  let f : {p // p ∈ bm.toList} → apply.MemberM := fun p => Classical.choose (hspec p.1 p.2)
  have hf : ∀ p, p.1.1 = apply.memberKey (f p).id ∧ p.1.2 = apply.memberEnc (f p) :=
    fun p => Classical.choose_spec (hspec p.1 p.2)
  refine ⟨bm.toList.attach.map f, fun k v => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have hp : (k, v) ∈ bm.toList := (GMap.mem_toList bm k v).2 h
    exact ⟨f ⟨(k, v), hp⟩, List.mem_map.2 ⟨⟨(k, v), hp⟩, List.mem_attach _ _, rfl⟩, (hf ⟨(k, v), hp⟩).1,
      (hf ⟨(k, v), hp⟩).2⟩
  · obtain ⟨mm, hmm, rfl, rfl⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hmm
    have h1 := (GMap.mem_toList bm p.1.1 p.1.2).1 p.2
    rw [(hf p).1, (hf p).2] at h1
    exact h1
  · rw [List.map_map]
    refine bootR_nodup_map_on ?_ (bootR_nodup_attach (GMap.NoDup_map_to_list bm))
    intro p _ q _ hpq
    have hk : p.1.1 = q.1.1 := by
      rw [(hf p).1, (hf q).1]; simp only [Function.comp_apply] at hpq; rw [hpq]
    have hv : p.1.2 = q.1.2 := by
      have h1 := (GMap.mem_toList bm p.1.1 p.1.2).1 p.2
      have h2 := (GMap.mem_toList bm q.1.1 q.1.2).1 q.2
      rw [hk] at h1; rw [h1] at h2; exact Option.some.inj h2
    exact Subtype.ext (Prod.ext hk hv)

/-- **A decoding `members_removed` bucket's keys are some ids' keys.** -/
theorem bootR_removed_list (br : backend.BktData)
    (hr : ∀ k v, br.lookup k = some v → ∃ id, k = apply.memberKey id) :
    ∃ rs : List w64, ∀ k, (br.lookup k).isSome = true ↔ ∃ id ∈ rs, k = apply.memberKey id := by
  classical
  have hspec : ∀ p ∈ br.toList, ∃ id, p.1 = apply.memberKey id :=
    fun p hp => hr p.1 p.2 ((GMap.mem_toList br p.1 p.2).1 hp)
  let g : {p // p ∈ br.toList} → w64 := fun p => Classical.choose (hspec p.1 p.2)
  have hg : ∀ p, p.1.1 = apply.memberKey (g p) := fun p => Classical.choose_spec (hspec p.1 p.2)
  refine ⟨br.toList.attach.map g, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    have hp : (k, v) ∈ br.toList := (GMap.mem_toList br k v).2 hv
    exact ⟨g ⟨(k, v), hp⟩, List.mem_map.2 ⟨⟨(k, v), hp⟩, List.mem_attach _ _, rfl⟩, hg ⟨(k, v), hp⟩⟩
  · obtain ⟨id, hid, rfl⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hid
    have h1 := (GMap.mem_toList br p.1.1 p.1.2).1 p.2
    rw [← hg p, h1]; rfl

/-- **`buildConfStateFromV3store`'s conf state is `v3ConfStateIs`** (`v3ConfStateIs`'s witness: the decoded
members, by `membersOf_decode`): of the keys `keys` the read returns (each id of the decoded members once), the
non-learners as voters and the learners as learners, at any data `D` whose `members` bucket is the backend's
tracked one `bk`'s. -/
theorem v3ConfStateIs_of_keys (D : backend.Data) (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk)
    (hDm : (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅)
    (keys : List w64) (hk : ∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome)
    (hnd : keys.Nodup) :
    v3ConfStateIs D (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
      (keys.filter (membership.learnerOfBk bk)) [] [] false) := by
  obtain ⟨hm, hr⟩ := hdec
  obtain ⟨ms, hms, hndms⟩ := bootR_members_list _ hm
  obtain ⟨rs, hrs⟩ := bootR_removed_list _ hr
  obtain ⟨h1, -⟩ := membership.membersOf_decode_holds (bk.lookup go!"members")
    (bk.lookup go!"members_removed") ms rs hms hndms hrs
  have hdecE : membership.membersOfBk bk =
      membership.membersOf (bk.lookup go!"members") (bk.lookup go!"members_removed") := rfl
  -- the keys are the members' ids
  have hkm : ∀ k, k ∈ keys ↔ k ∈ ms.map (·.id) := by
    intro k
    rw [hk k, hdecE, ← Option.isSome_map (f := (·.2)), h1 k, Option.isSome_map, List.find?_isSome]
    simp only [decide_eq_true_eq, List.mem_map]
  have hperm : keys ≡ₚ ms.map (·.id) := (List.perm_ext_iff_of_nodup hnd hndms).2 hkm
  -- a member's learner flag as the read sees it
  have hlrn : ∀ mm ∈ ms, membership.learnerOfBk bk mm.id = mm.isLearner := by
    intro mm hmm
    unfold membership.learnerOfBk
    rw [hdecE, h1 mm.id]
    have hs : (ms.find? (fun x => decide (x.id = mm.id))).isSome := by
      rw [List.find?_isSome]; exact ⟨mm, hmm, by simp⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have hxm := List.mem_of_find?_eq_some hx
    have hxi : x.id = mm.id := by simpa using List.find?_some hx
    have : x = mm := bootR_inj_of_nodup_map hndms hxm hmm hxi
    rw [hx, this]; rfl
  refine ⟨ms, ?_, hndms, ?_, ?_, rfl, rfl, rfl⟩
  · intro k v; rw [hDm]; exact hms k v
  · refine (hperm.filter _).trans ?_
    rw [List.filter_map]
    refine (List.Perm.of_eq (congrArg _ (List.filter_congr fun mm hmm => ?_)))
    simp only [Function.comp_apply, hlrn mm hmm]
  · refine (hperm.filter _).trans ?_
    rw [List.filter_map]
    refine (List.Perm.of_eq (congrArg _ (List.filter_congr fun mm hmm => ?_)))
    simp only [Function.comp_apply, hlrn mm hmm]

/-- **An image's membership buckets decode** (`membersDecode_restModel` through the leased image's rest buckets),
at any bucket map agreeing with the image's data on them. -/
theorem membersDecode_of_image (γk : KVNames) (bootLog : List EntryM) (i : w64) (L : List EntryModel)
    (D : backend.Data) (bk : GMap GoString backend.BktData) (hI : imageRestAt γk bootLog i L D)
    (hbk : ∀ n, membership.memberBkts n → bk.lookup n = D.lookup n) : membership.membersDecode bk := by
  obtain ⟨f, -, hf⟩ := imageRestAt_rest hI
  have hdec := membersDecode_restLeasesWith f (kvLeases γk L).ids _
    (membersDecode_restModel γk.c0 bootLog L)
  unfold membership.membersDecode at hdec ⊢
  rw [hbk _ (Or.inl rfl), hbk _ (Or.inr rfl), hf _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide),
    hf _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)]
  exact hdec

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The files nothing purged, maybe torn, at `σ`'s base pair** (`walFilesSnapT`: the newest valid pair is the
base when nothing is purged, `walFilesFacts_base_cut0`; as `walFilesR_walFilesSnap`, keeping the torn case out of
the statement: the left disjunct always holds of a cut-`0` history). -/
theorem walFilesRT_walFilesSnapT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRT a id cid σ Hs ⊢ walFilesSnapT a id cid σ Hs (basePair σ) := by
  unfold walFilesRT walFilesSnapT
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  obtain ⟨hfc, hcut, hpur⟩ := hf
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact ⟨hfc, hcut, hpur⟩
  ileft
  ipureintro
  cases hs : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
  | none =>
    exfalso
    rw [walNewestPair_none, hcut] at hs
    simp [walValidSnaps] at hs
  | some s =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hfc
    have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩ hcut
    have hs' : s = basePair σ := by
      unfold basePair; rw [hb]
    rw [hs']

/-- **The conf state's fresh cell, owned** (`csPts_of_struct` at `buildConfStateFromV3store`'s value: its voters
and learners slices owned, the rest zero). -/
theorem csOwn_of_struct (p : Loc) (sv sl : GoSlice) (vs ls : List w64) (E : CoPset) :
    (p ↦ ({ (zero_val raftpb.ConfState) with Voters' := sv, Learners' := sl } : raftpb.ConfState) ∗
      sv ↦* vs ∗ sl ↦* ls : IProp GF) ⊢ |={E}=> ownCSM p (DFrac.own 1) (ConfStateM.mk vs ls [] [] false) := by
  iintro ⟨Hp, Hv, Hl⟩
  ihave Hn1 : (slice.nil ↦* ([] : List w64) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hn2 : (slice.nil ↦* ([] : List w64) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave #Hz : (cellRO null false : IProp GF) $$ []
  · iapply cellRO_null
  imod csPts_of_struct p { (zero_val raftpb.ConfState) with Voters' := sv, Learners' := sl }
      (ConfStateM.mk vs ls [] [] false) E rfl $$ [Hp Hv Hl Hn1 Hn2] with Hcs
  · dsimp only; iframe Hp Hv Hl Hn1 Hn2 Hz
  imodintro
  iExactEq Hcs
  change csPts p (DFrac.own 1) (ConfStateM.mk vs ls [] [] false) (decide (null ≠ null)) = _
  simp

end defs

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootBackendRowsR` with the raft-term mirror at `t`** (`bootstrapBackend` leaves it at `0`; the restart's
`bootstrapWALFromSnapshot` sets it to the hard state's term, `rtMax 0 t = t`). -/
def bootBackendRowsRAt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Lk : TLink GF := TLink.triv) (rd : Bool := false) :
    IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThread γA ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci t ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    -- (I-CU; W68 lead 3) `bootBackendRowsR`'s RT0 observation, carried (persistent; usable only with `ciRaftTerm 0`)
    "#HbootRT0" ∷ bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ backend.bPath d.γB.db (config.backendPathOf cfg.DataDir') ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- `bootBackendRowsR` is `bootBackendRowsRAt` at term `0`. -/
theorem bootBackendRowsR_at (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF := TLink.triv) :
    bootBackendRowsR (GF := GF) cfg bk γA cil d cl Lk = bootBackendRowsRAt cfg bk γA cil d cl (W64 0) Lk := rfl

/-- **The restart's parts join into `bootOkR`** (`bootOk_of_parts`'s restart analogue): the records, the round
tripper, the reopened WAL (`wal.restartOk`), the snapshotter, the raft record (`bootRaftBuiltR` at the conf state
`cs` the backend's members give, `v3ConfStateIs`), the registry's authority at a registry `M` not holding the new
storage (the key-freshness premise `hM`), the cluster after `Finalize` with `Members()`' rows (R1's law), the
backend's rows with the raft-term mirror at the hard state's term, and the constructor's post with the reader pool
built (`bootNewPool`), on the image's data `D` at the index `i`. The registration is a ghost update. -/
theorem bootOkR_of_parts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64) (cs : ConfStateM)
    (ps : List w64) {U : w64 → Option (List GoString)}
    -- (k0, ledger 2026-12-12, (a′)) the lock's URL map the boot members' (`bootOkR`'s `HclBe` at it)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hM : M !! bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (rd : Bool := false) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOk cfg id cid bw.w' σ Hs ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      -- (F12 (A3), 2026-12-10) the members of the applied boot prefix (`restModelAt`), and `Members()` their ids
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem
        U (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk ∗
      -- (2026-12-11, ledger "`bootClusterRows.spec` …": until then the persistent `srvMembersDir`) the recovered
      -- members the directory's (the cluster not nil: `bootClusterDoneR`'s)
      ⌜membersDirOk (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem
        (ps.take (min (uint.nat i) γ.boot.length)) dir⌝ ∗
      -- (lease 7(b), 2026-12-09) the members' peer URLs the directory's
      srvClusterDir bc.cl' dir ∗
      bootBackendRowsRAt cfg bk γA cil d γ.cl σ.hs.Term' Lk rd ∗
      bootNewPool d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D ∗
      -- (claim tie step 4) the apply thread's half of the backend's claim ghost (`bootOkR`'s `Hck`)
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half)
        (claimOfP d.P D) ∗
      -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootOkR`'s `HrDirs`)
      srvRestartDirs cfg.DataDir' ⊢
    |==> bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (Ir := Ir) (rd := rd) := by
  subst hUb
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, #Hss, Hr, Hrauth, Hcl, #Hmembers, #Hrcd, Hbe, Hnew,
    Hck, Hdirs⟩
  iunfold bootRaftBuiltR at Hr
  iNamed Hr
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  iunfold bootBackendRowsRAt at Hbe
  iNamed Hbe
  imod (memStorReg_register M bv.storage' γs hM) $$ Hrauth with ⟨Hrauth, #Hreg⟩
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  imodintro
  iunfold bootOkR
  iunfold bootOkRK
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, [], ps, [], cid, cil, γA, d
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hwal Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hrcd Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt
    Hnew Hck Hlate Hpath Hbfile Hdirs
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr
  · iexact Hprt
  isplitr
  · ipureintro
    exact ⟨hcfg, hhb, hlg, hcid, hne, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr
  · ipureintro; exact Hlty
  isplitr
  · ipureintro; exact hM
  isplitl [Hrest]
  · iexists cs
    iframe Hrest
    ipureintro; exact hcs
  isplitr
  · ipureintro; exact Hγsz
  isplitr
  · ipureintro; exact hid
  isplitr
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact Hclnn
  isplitr
  · ipureintro; exact Hci
  isplitr
  · ipureintro; exact HγB
  isplitr
  · ipureintro; exact Hbe
  isplitr
  · ipureintro; exact ⟨hm0, hi, hrk0⟩
  ipureintro; intro _ h; cases h

end boot

end EtcdGrove
end Perennial
