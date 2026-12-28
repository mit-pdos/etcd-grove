/- Lean-first. I-L, I-B. The key bucket of the registered store at the commit.
The image is taken while holding the observation's actual backend views. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentICB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILSwapTest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. Read the registered store under the commit mask. Agree both
mirrors, rule out pending writes with the lock, and return every share.
The compaction mirror is independent of the log mirror. Reg names
the registration's lock, which may be hidden by srvShareQ. The observation
frames its own Pk throughout. -/
theorem obsInX_mvccImage (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (E : CoPset) (hk : ↑kvsN ⊆ E) (hm : ↑mvccN ⊆ E ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (bk : mvcc.KBReal) (Pk : IProp GF) (S : Data) (X : VData)
    (q ql qc : Qp) (log : mvcc.Log) (pd : Option (List mvcc.Change)) (c : Int) (Reg : IProp GF := Pk) :
    kvStoreInv kv γm γr on γs ∗ mvccBackend γm q (etcdStorage bk) Reg ∗
      ghostVar γs.st ql (log, pd) ∗ ghostVar γs.cr qc c ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ={E}=∗
    mvccBackend γm q (etcdStorage bk) Reg ∗
      ghostVar γs.st ql (log, pd) ∗ ghostVar γs.cr qc c ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      ⌜pd = none ∧ imageStOk log c⌝ ∗ □ mvccRegd bk ∗ ∃ u : Bool, □ mvccImage S log c u := by
  haveI := fun σ => Hp.2.2.2.2.2.1 γm σ
  haveI := Hp.1 kv γm
  iintro ⟨Hi, HB, Hl, Hc', Ho⟩
  iunfold kvStoreInv at Hi
  icases Hi with ⟨#Hm, #Hi⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, HR, Hf, %hwfS⟩
  imod inv_acc hk $$ Hi with ⟨⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx, >#Hnn, >#Hrc, >#Hco⟩, Hclose⟩
  icombine Hst Hl gives %he
  icombine Hcr Hc' gives %hc
  ihave ⟨Hs, %hf⟩ := mvccState_facts Hr kv γm σ $$ [Hs]
  · iframe Hm Hs
  imod Hc (E ∖ ↑kvsN) kv γm σ q bk Reg S X hm $$ [Hs HB HW Hv Hd Hf] with
    ⟨Hs, HB, HW, Hv, Hd, Hf, %hp, #Hreg, %u, #Himg⟩
  · iframe Hm Hs HB HW Hv Hd Hf
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
  · inext
    iexists σ
    iframe Hs Hst Hcr Hsl Hnl Hnx Hnn Hrc Hco
  have heq := Prod.mk.inj he.2
  have hσ := stAt_of σ log c (Prod.ext heq.1 hp) hc.2
  imodintro
  iframe HB Hl Hc' Hreg
  isplitl [HW HPk Hv Hd Hh HR Hf]
  · iunfold obsInX; iframe HW HPk Hv Hd Hh HR Hf; ipureintro; exact hwfS
  isplitr
  · ipureintro
    exact ⟨heq.2.symm.trans hp, hσ ▸ hf.1, heq.1 ▸ hf.2.1⟩
  iexists u
  rw [← heq.1, ← hc.2]
  iexact Himg

/-- I-L. Both levels can be opened inside the actual backend commit
mask for a database named by its path. -/
theorem srvLentKey_mask (path : GoString) :
    (↑kvsN : CoPset) ⊆ (⊤ ∖ ↑(dbNs path)) ∖ ↑cmtN ∧
    (↑mvccN : CoPset) ⊆ ((⊤ ∖ ↑(dbNs path)) ∖ ↑cmtN) ∖ ↑kvsN := by
  have hkd : (↑kvsN : CoPset) ## ↑(dbNs path) := by
    unfold kvsN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hmd : (↑mvccN : CoPset) ## ↑(dbNs path) := by
    unfold mvccN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hkc : (↑kvsN : CoPset) ## ↑cmtN := by
    unfold kvsN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hmc : (↑mvccN : CoPset) ## ↑cmtN := by
    unfold mvccN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hmk : (↑mvccN : CoPset) ## ↑kvsN := ndot_ne_disjoint nroot (by decide)
  constructor
  · intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun e => hkd p ⟨h, e⟩⟩, fun e => hkc p ⟨h, e⟩⟩
  · intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun e => hmd p ⟨h, e⟩⟩, fun e => hmc p ⟨h, e⟩⟩, fun e => hmk p ⟨h, e⟩⟩

/-- I-L. Both branches of the hook identify a committed prefix of the saved
length for a boot-free log. Keep the certificate available to the rest proof. -/
theorem srvLentKey_prefix (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data)
    (hz : γr.raft.ai0 = W64 0) :
    srvHk (GF := GF) γr k0 n0 P S ⊢ ∃ B : List EntryModel,
      srvRLogLb γr.raft B ∗ ⌜uint.nat (metaIdx S) = B.length⌝ := by
  unfold srvHk ilCert
  iintro (H | H)
  · icases H with ⟨%B, #HB, %he, -⟩
    iexists B
    iframe HB
    ipureintro
    rw [hz, show uint.Z (W64 0) = 0 from rfl] at he
    change uint.nat (bkImage.metaIdxOf S) = B.length
    have : (uint.nat (bkImage.metaIdxOf S) : Int) = uint.Z (bkImage.metaIdxOf S) := by simp [uint.nat]
    omega
  · icases H with ⟨%B, #HB, %he⟩
    iexists B
    iframe HB
    ipureintro
    exact he.2.1.trans he.1.symm

/-- I-L. The committed prefix B supplied by the hook is inside the apply
window. Its log agrees with the link's mirror even if the two prefixes
have different lengths. Read the key bucket at B's compaction revision. -/
theorem obsInX_key (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (bk : mvcc.KBReal) (Pk : IProp GF) (S : Data) (X : VData) (q qc : Qp)
    (s : ApplyState) (B : List EntryModel) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (hz : γr.raft.ai0 = W64 0) (hi : uint.nat (metaIdx S) = B.length)
    (hpd : s.pending = false) (hok : commitOk s (metaIdx S)) :
    kvStoreInv kv γm γr on nm.γs ∗ mvccBackend γm q (etcdStorage bk) Pk ∗
      ixLinkAt γr.raft.raft nm s ∗ ghostVar nm.γs.cr qc (crevOf γr.kv B) ∗ srvRLogLb γr.raft B ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
    mvccBackend γm q (etcdStorage bk) Pk ∗
      ixLinkAt γr.raft.raft nm s ∗ ghostVar nm.γs.cr qc (crevOf γr.kv B) ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗
      ⌜imageStOk (kvModel γr.kv B) (crevOf γr.kv B)⌝ ∗
      ∃ u : Bool, □ mvccImage S (kvModel γr.kv B) (crevOf γr.kv B) u := by
  iintro ⟨Hi, HB, Hl, Hcr, #Hlog, Ho⟩
  iunfold ixLinkAt at Hl
  icases Hl with ⟨%pd, %A, Hst, #HA, Hc', %hw, #Hids, Ht⟩
  have ha : uint.Z s.eff ≤ uint.Z nm.ai0 + A.length ∧ uint.Z nm.ai0 + A.length ≤ uint.Z s.p := by
    rcases hw with h | ⟨h, -⟩
    · exact h
    · simp [hpd] at h
  have hb : uint.Z s.eff ≤ uint.Z nm.ai0 + B.length ∧ uint.Z nm.ai0 + B.length ≤ uint.Z s.p := by
    have hh : γr.raft.ai0 = nm.ai0 := congrArg ServerRaftNames.ai0 hbase
    rw [← hh, hz, show uint.Z (W64 0) = 0 from rfl]
    unfold commitOk at hok
    have : (uint.nat (metaIdx S) : Int) = uint.Z (metaIdx S) := by simp [uint.nat]
    omega
  ihave #HB' : srvRLogLb (GF := GF) (lateRN γr.raft.raft nm) B $$ []
  · rw [← hbase]; iexact Hlog
  ihave %he := idRows_agree γr.raft.raft nm (uint.Z s.eff) (uint.Z s.p) A B ha hb $$ [Hids HA HB']
  · iframe Hids HA HB'
  have he' : kvModel nm.γk A = kvModel γr.kv B := he.trans (by rw [hkv])
  rw [hns]
  obtain ⟨hk, hm⟩ := srvLentKey_mask path
  imod obsInX_mvccImage Hp Hr Hc _ hk hm kv γm γr on nm.γs bk Pk S X q (1 : Qp).half.half.half qc
      (kvModel nm.γk A) pd (crevOf γr.kv B) $$ [Hi HB Hst Hcr Ho] with
    ⟨HB, Hst, Hcr, Ho, %hf, -, %u, #Himg⟩
  · iframe Hi HB Hst Hcr Ho
  imodintro
  iframe HB Hcr Ho
  isplitl [Hst Hc' Ht]
  · iunfold ixLinkAt
    iexists pd, A
    iframe Hst HA Hc' Hids Ht
    ipureintro; exact hw
  rw [← he']
  isplitr
  · ipureintro; exact hf.2
  iexists u
  iexact Himg

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The claim key belongs to the registered backend's hook keys.
Return both owners of the claim mirror after comparing them. -/
theorem obsInX_metaClaim (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) (a : w64) (qa : Qp := (1 : Qp).half) :
    obsInX bk.γB bk.P (mvccW bk.gx) (batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir Q)) S X ∗
      dghostVar π.ck (DFrac.own qa) a ⊢
    obsInX bk.γB bk.P (mvccW bk.gx) (batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir Q)) S X ∗
      dghostVar π.ck (DFrac.own qa) a ∗
      ⌜metaIs S (metaIdx S, metaTermOf S) ∧
        (claimNum (backend.dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = a ∧ mvcc.svKeyOk S)⌝ := by
  iintro ⟨Ho, Ha⟩
  -- (#102 item 11 stage 2) the stored storage version's bound: the backend's own, at every commit point
  ihave %hsv := obsInX_svKeyOk bk _ _ S X $$ Ho
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, HQ⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree bk.γB.hkd _ _ _ _ $$ Hh Hh'
  have hm : metaIs S mm := metaIs_of_hkData hP heq.symm Hm
  iunfold metaCk at Hck
  ihave %hck := dghostVar_agree _ _ _ _ _ $$ Hck Ha
  iframe Ha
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
      iunfold metaCk
      iframe Hh' Hck Hrk
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh
  ipureintro
  constructor
  · rw [metaIdx_of_metaIs hm, metaTermOf_of_metaIs hm]
    exact hm
  · rw [← claimOfP_KB bk S, ← claimOfP_of_hkData heq]
    exact ⟨hck, hsv⟩


/-- I-L, I-B. Assemble the actual saved rows at the write. The apply link
and the external compaction and claim shares are returned. The zero-index
rest image is a separate obligation of the startup writer. -/
theorem obsInX_savedRows (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (bk : mvcc.KBReal) (γ : ApplyNames) (π : ApplyPhys) (Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (q qc : Qp) (k0 : Nat) (s : ApplyState) (B : List EntryModel)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) (hP : ciKeys bk.P)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (hz : γr.raft.ai0 = W64 0) (hi : uint.nat (metaIdx S) = B.length)
    (hpd : s.pending = false) (hok : commitOk s (metaIdx S))
    (hrest : B = [] → restImgI γr k0 B S) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir Q)
    kvStoreInv kv γm γr on nm.γs ∗ mvccBackend γm q (etcdStorage bk) Pk ∗
      ixLinkAt γr.raft.raft nm s ∗ ghostVar nm.γs.cr qc (crevOf γr.kv B) ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half) (kvClaim γr.kv B) ∗ srvRLogLb γr.raft B ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
    mvccBackend γm q (etcdStorage bk) Pk ∗
      ixLinkAt γr.raft.raft nm s ∗ ghostVar nm.γs.cr qc (crevOf γr.kv B) ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half) (kvClaim γr.kv B) ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pk S X ∗ hkSavedRows γr k0 S := by
  intro Pk
  iintro ⟨Hi, HB, Hl, Hcr, Hck, #Hlog, Ho⟩
  imod obsInX_key Hp Hr Hc kv γm γr on nm bk Pk S X q qc s B path hns hbase hkv hz hi hpd hok
      $$ [Hi HB Hl Hcr Ho] with ⟨HB, Hl, Hcr, Ho, %himg, %u, #Himg⟩
  · iframe Hi HB Hl Hcr Hlog Ho
  ihave ⟨Ho, Hck, %hm⟩ := obsInX_metaClaim γr.raft.raft.cl γ π bk hP Ir Q S X (kvClaim γr.kv B)
    $$ [Ho Hck]
  · iframe Ho Hck
  ihave ⟨Ho, Hp⟩ := obsInX_ciPair γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X $$ Ho
  imodintro
  iframe HB Hl Hcr Hck Ho
  iunfold hkSavedRows
  isplitr
  · iexists B, u
    iframe Hlog Himg
    ipureintro; exact ⟨hi, hrest, hm.1, himg, hm.2⟩
  icases Hp with (%h | #Hp)
  · ileft; ipureintro; exact h
  · iright; iexact Hp

/-- I-L. Projection for a stage proof that already gets its stored pair
and meta evidence from the batch lock. -/
theorem hkSavedRows_key (γr : ReadNames) (k0 : Nat) (S : Data) :
    hkSavedRows (GF := GF) γr k0 S ⊢
    ∃ (A : List EntryModel) (u : Bool), srvRLogLb γr.raft A ∗
      ⌜uint.nat (metaIdx S) = A.length ∧
        (A = [] → restImgI γr k0 A S) ∧
        imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
        (claimNum (dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γr.kv A ∧ mvcc.svKeyOk S)⌝ ∗
      mvcc.api.mvccImage S (kvModel γr.kv A) (crevOf γr.kv A) u := by
  iintro H
  iunfold hkSavedRows at H
  icases H with ⟨⟨%A, %u, HB, %h, Himg⟩, -⟩
  iexists A, u
  iframe HB Himg
  ipureintro
  exact ⟨h.1, h.2.1, h.2.2.2⟩

#print axioms obsInX_mvccImage
#print axioms obsInX_key
#print axioms srvLentKey_prefix
#print axioms obsInX_savedRows
#print axioms hkSavedRows_key
end Perennial.EtcdGrove.etcd_dist.Skel
