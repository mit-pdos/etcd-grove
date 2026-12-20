/- Read the Maintenance hash under the store invariant. A compaction's
retention permit and its committed witness serve different purposes. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashSample

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb etcd_dist
open go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The concrete store on a chain which can reach the compaction
backend. The crash theorem starts with alarmChain true false false. -/
abbrev hashStoreInv (kv : GoInterface) (γ : MvccName) (γr : ReadNames) (γs : srvApi.KVSNames) :
    IProp GF :=
  iprop(srvApi.kvStoreInv kv γ γr false γs ∗ ⌜apply.chainCompacts γr.kv.ch0 = true⌝)

omit package_sem raftAsm in
/-- Both fields come from one state, even if the digest itself is cached.
Opening before the call would not give the right sample. -/
theorem hashKV_read (hp : persistent.law (GF := GF)) (kv : GoInterface)
    (γ : MvccName) (γr : ReadNames) (γs : srvApi.KVSNames) :
    hashStoreInv (GF := GF) kv γ γr γs ⊢
      srvApi.auRead γ (fun σ => iprop(srvApi.kvNx γr σ.log ∗ compactCommitted γr σ.crev)) := by
  haveI := fun σ => hp.2.2.2.2.2.1 γ σ
  iintro ⟨Hk, %hchain⟩
  iunfold srvApi.kvStoreInv at Hk
  icases Hk with ⟨-, #Hinv⟩
  iunfold srvApi.auRead
  iauintro
  unfold atomic_acc
  have Hdisj := srvApi.kvsN_mvccN
  iinv Hinv with ⟨%σ, >Hs, Hst, Hcr, Hsl, Hnl, >#Hnx, Hnx', Hrc, >#Hco⟩ Hclose
  ihave #Hc : compactCommitted γr σ.crev $$ []
  · iunfold srvApi.crevOk at Hco
    iapply kvCpAt_committed γr _ hchain $$ Hco
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑mvccN) \ ↑srvApi.kvsN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hs
  isplit
  · iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl Hnx' Hrc] with -
    · inext; iexists σ; iframe; iframe Hnx Hco
    imodintro; iempintro
  · iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl Hnx' Hrc] with -
    · inext; iexists σ; iframe; iframe Hnx Hco
    imodintro; iframe Hnx Hc


open Net

/-- The hash method stored by NewMaintenanceServer, specialized to
HashKV's wire continuations. The RPC creates its header and fills in the
three answer fields. The requested revision may differ from both the
returned hash revision and the header. -/
def hashKVMethod (γ : ServerRaftNames) (γk : KVNames) (g : MvccName) (hs : GoInterface) :
    IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜hs = interface.mkOk ty v⌝ ∗
    □ ∀ (md : GrpcMd) (q : HashKVReqC) (Φ : HashKVRespC → IProp GF) (Ψ : GoString → IProp GF),
      {{ levelTok 0 ∗ mvccReaders g 1 ∗
          maintSpecMd (etcdHashKVSpecV (hashAnswerOk γ γk)) md q Φ Ψ }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #q.revision))
      {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
          levelTok 0 ∗ mvccReaders g 1 ∗ mvcc.hashErrOk err ∗
          ((⌜err = GoInterface.nil⌝ ∗
            ∀ (h : Option HdrC) (uf : List w8), Φ ⟨h, kh.Hash', kh.CompactRevision', kh.Revision', uf⟩) ∨
           (⌜err ≠ GoInterface.nil ∧ q.revision ≠ W64 0⌝ ∗ □ ∀ d, Ψ d)) }})

instance hashKVMethod_persistent (γ : ServerRaftNames) (γk : KVNames)
    (g : MvccName) (hs : GoInterface) :
    Persistent (hashKVMethod (GF := GF) γ γk g hs) := by
  unfold hashKVMethod; infer_instance

/-- Use the common committed history for the server's registered method.
Each invocation obtains its own read update. -/
theorem hashKVMethod_of_store (hp : persistent.law (GF := GF))
    (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (hm : v3rpc.memberOf γ γk γr)
    (kv : GoInterface) (g : MvccName) (γs : srvApi.KVSNames) (hs : GoInterface) :
    hashStoreInv (GF := GF) kv g γr γs ∗ hashStoreAnswer g hs ⊢ hashKVMethod γ γk g hs := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) kv g γr false γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp kv g _ _ γs
  iintro ⟨#Hk, #Hs⟩
  iunfold hashStoreAnswer at Hs
  icases Hs with ⟨%ty, %v, %he, #Hcall⟩
  iunfold hashKVMethod
  iexists ty, v
  isplitr
  · ipureintro; exact he
  imodintro
  iintro %md %q %Φ %Ψ %R
  imodintro
  iintro ⟨Ht, Hr, Hmd⟩ HR
  iunfold maintSpecMd at Hmd
  icases Hmd with ⟨Hrpc, #Hdeny⟩
  ihave Hau := hashKV_read hp kv g γr γs $$ Hk
  iapply Hcall $$ %q.revision %(fun σ => iprop(srvApi.kvNx γr σ.log ∗ compactCommitted γr σ.crev))
    %R [$Ht $Hr Hau]
  · iunfold srvApi.auRead at Hau; iexact Hau
  inext
  iintro %kh %cur %err ⟨Ht, Hr, #He, Hpost⟩
  iapply HR
  iframe Ht Hr He
  by_cases h : err = GoInterface.nil
  · subst err
    ileft
    isplitr
    · ipureintro; rfl
    iintro %header %uf
    iapply hashKV_reply γ γk γr hm q Φ kh cur
      ⟨header, kh.Hash', kh.CompactRevision', kh.Revision', uf⟩ rfl rfl rfl
    iframe Hrpc Hpost
  · iright
    iframe Hdeny
    iunfold hashSamplePost at Hpost
    icases Hpost with ⟨%σ, -, %hs⟩
    ipureintro; exact ⟨h, fun hz => h (hs.1 hz)⟩

end Perennial.EtcdGrove.CorruptionCheck

end
