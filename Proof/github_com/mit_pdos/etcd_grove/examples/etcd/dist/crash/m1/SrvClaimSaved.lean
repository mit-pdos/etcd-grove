/- Lean-first (no Rocq counterpart). I-L, I-B. **The join into `hkSavedRows` at the real saved store**
(#92 7704108980): the active post-hook locked case of the backend's commit law, without `heldWriter`.

Inputs (other producers, taken here as resources of the entailments, never `hkSavedRows` itself):
* `crActive γr k0 v S m p`: the active arm of codex-1's `crReadLocked` (`SnapshotRow.readLocked`'s `I`, with
  `imageStOk` and `mvccImage` at `crevOf γr.kv B` instead of an existential `c`), at the index `m` it reads `B` at
  (`readLocked`: `m = ciEff γ s.k`) and the processed index `p = s.p` it reads `D` at;
* `lpClaimAt γr S p`: the claim slot's observation at release (`lp_observer_release`'s result on
  `p2-claim/2026-12-14`): the stored claim number of `S` is `kvClaim` of the committed prefix at `p`.

The stored pair, its CI row and the meta keys come from the observer (`obsInX` over the real
`batchLockInv`/`metaTMR`, returned whole), the zero prefix from the initialized row evidence `hi0` (the hook's
`uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`, as `registeredHk`'s and `commit35_registered`'s `hz`).

* `hkSavedRows_crActive`: the join at `metaIdx S = m`;
* `obsInX_hkSavedRows`: the same with the meta and CI-pair rows read off the observer;
* `obsInX_cons_metaIdx`, `obsInX_frozen_metaIdx`: the saved index against the protocol's state (the batch lock's
  half of the stored-index mirror agrees with the invariant's);
* `obsInX_hkSavedRows_saved`: `crActive` read at the invariant's stored index `mi`;
* `obsInX_hkSavedRows_frozen`: `crActive` at `ciEff γ s.k` in the stored-index window;
* `obsInX_hkSavedRows_eff`: `crActive` at `ciEff γ s.k` outside it, given `s.k ≠ 0 → mi = s.k`. That premise is
  not a consequence of `consInvAt` (only `mi ≤ s.k`): `applyEntryNormal`'s deferred `SetConsistentIndex` outside the
  batch lock (`wp_ci_advance`) can move `ci` above the index the hook saved while the committer still holds the lock.

Defs tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The active arm of the locked read (`SnapshotRow.readLocked`'s `I`, at the compaction revision of `B`):
`B` the committed prefix at `m`, `D` the one at `p`, with the same compaction revision and claim, and the MVCC
image of `S` at `B`. -/
def crActive (γr : ReadNames) (k0 : Nat) (v : GMap GoString BktData) (S : Data) (m p : w64) : IProp GF :=
  iprop(∃ (B D : List EntryModel) (u : Bool), srvRLogLb γr.raft B ∗ srvRLogLb γr.raft D ∗
    ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v ∧
      uint.Z p = uint.Z γr.raft.ai0 + D.length ∧
      crevOf γr.kv B = crevOf γr.kv D ∧ kvClaim γr.kv B = kvClaim γr.kv D ∧
      imageStOk (kvModel γr.kv B) (crevOf γr.kv B)⌝ ∗ □ mvccImage S (kvModel γr.kv B) (crevOf γr.kv B) u)

/-- I-L. The claim slot's observation: the stored claim of `S` is that of the committed prefix at `p`. -/
def lpClaimAt (γr : ReadNames) (S : Data) (p : w64) : IProp GF :=
  iprop(∃ D : List EntryModel, srvRLogLb γr.raft D ∗
    ⌜uint.Z γr.raft.ai0 + D.length = uint.Z p ∧
      claimNum (backend.dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γr.kv D ∧
      -- (#102 item 11 stage 2, 2026-12-22) and the backend's bound on the stored storage version
      mvcc.svKeyOk S⌝)

/-- I-L, I-B. The join: the read's `B` is the saved prefix (`metaIdx S = m`), its claim is the slot's through
`D` (the two prefixes at `p` are one), the zero prefix from `hi0`. -/
theorem hkSavedRows_crActive (γr : ReadNames) (k0 : Nat) (v : GMap GoString BktData) (S : Data) (m p : w64)
    (hz : γr.raft.ai0 = W64 0) (hm : metaIdx S = m)
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S)
    (hmeta : metaIs S (metaIdx S, metaTermOf S)) :
    crActive (GF := GF) γr k0 v S m p ∗ lpClaimAt γr S p ∗
      (⌜metaIdx S = W64 0⌝ ∨ □ srvCIPair γr.raft.raft.cl (metaIdx S) (metaTermOf S)) ⊢
      hkSavedRows γr k0 S := by
  iintro ⟨Hc, Hs, Hpair⟩
  iunfold crActive at Hc
  iunfold lpClaimAt at Hs
  icases Hc with ⟨%B, %D, %u, #HB, #HD, %hf, #Himg⟩
  icases Hs with ⟨%D', #HD', %hs⟩
  obtain ⟨hB, -, hD, -, hBD, hok⟩ := hf
  have hlen : D'.length = D.length := by omega
  ihave %he := srvRLogLb_eq_of_len γr D' D hlen $$ [$HD' $HD]
  subst he
  have e1 : (uint.nat (metaIdx S) : Int) = uint.Z (metaIdx S) := by simp [uint.nat]
  have hi : uint.nat (metaIdx S) = B.length := by
    rw [hz, show uint.Z (W64 0) = 0 from rfl, ← hm] at hB
    omega
  iunfold hkSavedRows
  isplitr [Hpair]
  · iexists B, u
    iframe HB Himg
    ipureintro
    refine ⟨hi, fun h => ?_, hmeta, hok, hs.2.1.trans hBD.symm, hs.2.2⟩
    subst h
    exact hi0 hi
  icases Hpair with (%h | #Hp)
  · ileft; ipureintro; exact h
  · iright; iexact Hp

/-- I-L. The observer's stored pair is `S`'s (the batch lock's hook data agrees with the observer's), and the
batch lock's half of the stored-index mirror agrees with any other share `q` of it. Everything is returned. -/
theorem obsInX_mt (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) (q : Qp) (mi : w64) :
    obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
      ghostVar (γ.withPh π).mt q mi ⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
        ghostVar (γ.withPh π).mt q mi ∗ ⌜metaIs S (metaIdx S, metaTermOf S) ∧ metaIdx S = mi⌝ := by
  iintro ⟨Ho, Hmi⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, HQ⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  ihave %hmi := ghostVar_agree _ _ _ _ _ $$ Hmt Hmi
  have hm : metaIs S mm := metaIs_of_hkData hP heq.symm Hm
  have hi : metaIdx S = mm.1 := metaIdx_of_metaIs hm
  have ht : metaTermOf S = mm.2 := metaTermOf_of_metaIs hm
  iframe Hmi
  isplitl
  · iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr HQ
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck Hrk
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh
  ipureintro
  refine ⟨?_, hi.trans hmi⟩
  rw [hi, ht]
  exact hm

/-- I-L. The observer's stored pair is `S`'s. -/
theorem obsInX_metaIs (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
        ⌜metaIs S (metaIdx S, metaTermOf S)⌝ := by
  iintro Ho
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, HQ⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hm : metaIs S mm := metaIs_of_hkData hP heq.symm Hm
  isplitl
  · iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr HQ
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck Hrk
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh
  ipureintro
  rw [metaIdx_of_metaIs hm, metaTermOf_of_metaIs hm]
  exact hm

/-- I-L, I-B. The join with the stored pair and the CI row read off the observer, which is returned. -/
theorem obsInX_hkSavedRows (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames)
    (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (v : GMap GoString BktData) (m p : w64)
    (hz : γr.raft.ai0 = W64 0) (hm : metaIdx S = m)
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir Q)) S X
    O ∗ crActive γr k0 v S m p ∗ lpClaimAt γr S p ⊢ O ∗ hkSavedRows γr k0 S := by
  intro O
  iintro ⟨Ho, Hc, Hs⟩
  ihave ⟨Ho, %hmeta⟩ := obsInX_metaIs γr.raft.raft.cl γ π γB P hP W Ir Q S X $$ Ho
  ihave ⟨Ho, Hpair⟩ := obsInX_ciPair γr.raft.raft.cl γ π γB P hP W Ir Q S X $$ Ho
  iframe Ho
  iapply hkSavedRows_crActive γr k0 v S m p hz hm hi0 hmeta
  iframe Hc Hs Hpair

/-- I-L. Against the protocol's state, the saved index is the invariant's stored index `mi`; with `ci` unloaded
it is the effective index. -/
theorem obsInX_cons_metaIdx (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (s : ApplyState) (mi : w64) (w : Bool) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X
    let C := iprop(consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w)
    O ∗ C ⊢ O ∗ C ∗ ⌜metaIdx S = mi ∧ (s.k = W64 0 → mi = ciEff (γ.withPh π) s.k)⌝ := by
  intro O C
  iintro ⟨Ho, HC⟩
  icases HC with (HC | HC)
  · iunfold consInvAt at HC
    icases HC with ⟨Hci, Hs, Hm, Hw, %h1, %h2, %h3, Hf, Hend⟩
    ihave ⟨Ho, Hm, %h⟩ := obsInX_mt cl γ π γB P hP W Ir Q S X _ mi $$ [$Ho $Hm]
    iframe Ho
    isplitl
    · ileft; iunfold consInvAt; iframe Hci Hs Hm Hw Hf Hend; ipureintro; exact ⟨h1, h2, h3⟩
    ipureintro
    refine ⟨h.2, fun hk => ?_⟩
    rw [h2 hk]; unfold ciEff; rw [ite_eq_left hk]
  · iunfold consFrozen at HC
    icases HC with ⟨Hci, Hs, Hq, Hm, Hw, %hf, Hend⟩
    ihave ⟨Ho, Hm, %h⟩ := obsInX_mt cl γ π γB P hP W Ir Q S X _ mi $$ [$Ho $Hm]
    iframe Ho
    isplitl
    · iright; iunfold consFrozen; iframe Hci Hs Hq Hm Hw Hend; ipureintro; exact hf
    ipureintro
    exact ⟨h.2, fun _ => hf.1⟩

/-- I-L. In the stored-index window the saved index is the effective index. -/
theorem obsInX_frozen_metaIdx (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (s : ApplyState) (mi : w64) (w : Bool) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X
    O ∗ consFrozen (γ.withPh π) s mi w ⊢
      O ∗ consFrozen (γ.withPh π) s mi w ∗ ⌜metaIdx S = ciEff (γ.withPh π) s.k⌝ := by
  intro O
  iintro ⟨Ho, HC⟩
  iunfold consFrozen at HC
  icases HC with ⟨Hci, Hs, Hq, Hm, Hw, %hf, Hend⟩
  ihave ⟨Ho, Hm, %h⟩ := obsInX_mt cl γ π γB P hP W Ir Q S X _ mi $$ [$Ho $Hm]
  iframe Ho
  isplitl
  · iunfold consFrozen; iframe Hci Hs Hq Hm Hw Hend; ipureintro; exact hf
  ipureintro
  exact h.2.trans hf.1

/-- I-L, I-B. The read at the invariant's stored index `mi`: no premise on the index. -/
theorem obsInX_hkSavedRows_saved (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames)
    (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (v : GMap GoString BktData) (s : ApplyState) (mi : w64) (w : Bool)
    (hz : γr.raft.ai0 = W64 0) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir Q)) S X
    let C := iprop(consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w)
    O ∗ C ∗ crActive γr k0 v S mi s.p ∗ lpClaimAt γr S s.p ⊢ O ∗ C ∗ hkSavedRows γr k0 S := by
  intro O C
  iintro ⟨Ho, HC, Hc, Hs⟩
  ihave ⟨Ho, HC, %h⟩ := obsInX_cons_metaIdx γr.raft.raft.cl γ π γB P hP W Ir Q S X s mi w $$ [$Ho $HC]
  iframe HC
  iapply obsInX_hkSavedRows γr k0 γ π γB P hP W Ir Q S X v mi s.p hz h.1 hi0
  iframe Ho Hc Hs

/-- I-L, I-B. The read at the effective index (`SnapshotRow.readLocked`'s), in the stored-index window. -/
theorem obsInX_hkSavedRows_frozen (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames)
    (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (v : GMap GoString BktData) (s : ApplyState) (mi : w64) (w : Bool)
    (hz : γr.raft.ai0 = W64 0) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir Q)) S X
    O ∗ consFrozen (γ.withPh π) s mi w ∗ crActive γr k0 v S (ciEff (γ.withPh π) s.k) s.p ∗ lpClaimAt γr S s.p ⊢
      O ∗ consFrozen (γ.withPh π) s mi w ∗ hkSavedRows γr k0 S := by
  intro O
  iintro ⟨Ho, HC, Hc, Hs⟩
  ihave ⟨Ho, HC, %h⟩ := obsInX_frozen_metaIdx γr.raft.raft.cl γ π γB P hP W Ir Q S X s mi w $$ [$Ho $HC]
  iframe HC
  iapply obsInX_hkSavedRows γr k0 γ π γB P hP W Ir Q S X v _ s.p hz h hi0
  iframe Ho Hc Hs

/-- I-L, I-B. The read at the effective index (`SnapshotRow.readLocked`'s) in either state, given that a loaded
`ci` is the stored index (`hpost`). Outside the window `hpost` is not implied by `consInvAt` (`mi ≤ s.k` only):
see the header. -/
theorem obsInX_hkSavedRows_eff (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames)
    (P : BParams) (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (v : GMap GoString BktData) (s : ApplyState) (mi : w64) (w : Bool)
    (hz : γr.raft.ai0 = W64 0) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S)
    (hpost : s.k ≠ W64 0 → mi = s.k) :
    let O := obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir Q)) S X
    let C := iprop(consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w)
    O ∗ C ∗ crActive γr k0 v S (ciEff (γ.withPh π) s.k) s.p ∗ lpClaimAt γr S s.p ⊢
      O ∗ C ∗ hkSavedRows γr k0 S := by
  intro O C
  iintro ⟨Ho, HC, Hc, Hs⟩
  ihave ⟨Ho, HC, %h⟩ := obsInX_cons_metaIdx γr.raft.raft.cl γ π γB P hP W Ir Q S X s mi w $$ [$Ho $HC]
  have he : metaIdx S = ciEff (γ.withPh π) s.k := by
    by_cases hk : s.k = W64 0
    · exact h.1.trans (h.2 hk)
    · rw [h.1, hpost hk]; unfold ciEff; rw [ite_eq_right hk]
  iframe HC
  iapply obsInX_hkSavedRows γr k0 γ π γB P hP W Ir Q S X v _ s.p hz he hi0
  iframe Ho Hc Hs

#print axioms hkSavedRows_crActive
#print axioms obsInX_hkSavedRows
#print axioms obsInX_cons_metaIdx
#print axioms obsInX_hkSavedRows_saved
#print axioms obsInX_hkSavedRows_frozen
#print axioms obsInX_hkSavedRows_eff

/-- The lock holder reads the real claim key using the current backend's
claim slot. At release the pending (p + 1) alternative is impossible.
Return both resources so the observer can put them back unchanged. -/
theorem obsInX_hkSavedRows_slot (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys)
    (bk : mvcc.KBReal) (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (v : GMap GoString BktData) (s : ApplyState) (mi : w64) (w : Bool)
    (nm : SrvLate) (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (hpd : s.pending = false) (hz : γr.raft.ai0 = W64 0)
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let O := obsInX (GF := GF) bk.γB bk.P (mvccW bk.gx)
      (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir Q)) S X
    let C := iprop(consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w)
    O ∗ C ∗ crActive γr k0 v S mi s.p ∗ lpSlotN γr.raft.raft nm π s ⊢
      O ∗ C ∗ lpSlotN γr.raft.raft nm π s ∗ hkSavedRows γr k0 S := by
  intro O C
  iintro ⟨Ho, HC, Himg, Hslot⟩
  iunfold lpSlotN at Hslot
  icases Hslot with ⟨%D,%a,#HD,Hck,%ha⟩
  icases obsInX_metaClaim γr.raft.raft.cl γ π bk hP Ir Q S X a lpQ $$ [$Ho $Hck] with ⟨Ho,Hck,%hm⟩
  ihave Hclaim : lpClaimAt (GF := GF) γr S s.p $$ []
  · iunfold lpClaimAt
    iexists D
    isplitr
    · rw [hbase]; iexact HD
    ipureintro
    have h0 : γr.raft.ai0 = nm.ai0 := congrArg ServerRaftNames.ai0 hbase
    rw [h0, ← hkv]
    refine ⟨?_, hm.2.1.trans ha.1, hm.2.2⟩
    exact ha.2.resolve_right (fun h => by simp [hpd] at h)
  icases obsInX_hkSavedRows_saved γr k0 γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X v s mi w hz hi0
    $$ [$Ho $HC $Himg $Hclaim] with ⟨Ho,HC,Hrows⟩
  iframe Ho HC Hrows
  iunfold lpSlotN
  iexists D,a; iframe HD Hck; ipureintro; exact ha

#print axioms obsInX_hkSavedRows_slot

end Perennial.EtcdGrove.etcd_dist.Skel
