/-
**The `NewServer` step of a member's start, for our start code and for etcd's** (`p2-su-mlaw`, 2026-12-24): `nsStepE` is
`MainLogger.nsStepB` for any server configuration of the member (`memberCfgAt`, `SrvCfg.lean`), with the error `Er` a parameter,
and for a start code that asks whether the member is initialized before it builds the configuration
(`server/embed/util.go`, `isMemberInitialized`):

  if !wal.Exist(dir) { return false }
  unsaved, err := wal.Unsaved(lg, dir)
  return err != nil || !unsaved

* After `Exist`, `NewServer` may be called with the initial cluster, or `Unsaved` may be called first, when `Exist` answered `true`.
* After `Unsaved`, `NewServer` may be called with the initial cluster, or, when the member is initialized, without one: a nil map
  and an empty token, as `embed.StartEtcd` does.

`nsStepE_toB`: at `errNe` it gives `MainLogger.nsStepB`, so the old step is an instance.
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.SrvCfg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Spec.errors.ErrOf

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The feature gate at `fgp`, as the interface the configuration holds. -/
abbrev gateI (fgp : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp

/-- The member's WAL directory, as both start codes name it (`memberCfgAt`'s `DedicatedWALDir`). -/
abbrev memberWalDir (cv : server.Config) : GoString :=
  go!"/tmp/etcd-grove-wal/" ++ cv.Name' ++ go!".etcd" ++ go!"/wal"

/-- **The initial cluster in the configuration** (persistent): with it (`im`), the token and the map from each member's name to
its peer URL; without it, a nil map and an empty token (`embed.StartEtcd` for an initialized member). -/
def srvCfgCluster (cv : server.Config) (pl : List server.Peer) (im : Bool) (cluster : Loc) (token : GoString) : IProp GF :=
  if im then
    iprop(∃ M : GMap GoString GoSlice, ⌜token = cv.Token' ∧ ∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')⌝ ∗
      cluster ↦$□ M ∗ [∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n)
  else iprop(⌜cluster = null ∧ token = go!""⌝)

instance srvCfgCluster_persistent (cv : server.Config) (pl : List server.Peer) (im : Bool) (cluster : Loc) (token : GoString) :
    Persistent (srvCfgCluster (GF := GF) cv pl im cluster token) := by
  unfold srvCfgCluster; cases im <;> infer_instance

/-- **`cfg` is a server configuration of the member `cv`** in the cluster `pl` (persistent), with or without the initial cluster
(`im`): `memberCfgAt` at free fields that are `Ok`, what it points to read-only, and the feature gate, `LeaseCheckpoint` off. -/
def srvCfgIs (cv : server.Config) (lg : Loc) (pl : List server.Peer) (im : Bool)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(∃ (o : SrvCfgOpts) (cluster : Loc) (token : GoString) (pu cu : GoSlice) (fgp : Loc) (bch : Bool),
    ⌜cfg = memberCfgAt cv lg o cluster token pu cu (gateI fgp) ∧ o.Ok cv ∧ fgp ≠ null ∧ 0 ≤ sint.Z cv.CorruptCheckTime'⌝ ∗
    srvCfgCluster cv pl im cluster token ∗
    pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
    isFeatureGate (gateI fgp) ∗ featureIs (gateI fgp) go!"CompactHashCheck" bch ∗ featureIs (gateI fgp) go!"LeaseCheckpoint" false)

instance srvCfgIs_persistent (cv : server.Config) (lg : Loc) (pl : List server.Peer) (im : Bool)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Persistent (srvCfgIs (GF := GF) cv lg pl im cfg) := by
  unfold srvCfgIs; infer_instance

/-- **`NewServer(cfg)` for a member at rest**, the environment and the thread token given: no server, an error `Er` holds of and the token, or the
built member (`nsStepB`'s success; `rb` is `Exist`'s answer: at `true` the initial corruption check may run first). -/
def newServerAt (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) (im rb : Bool) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Φ : val → IProp GF),
    srvCfgIs cv lg pl im cfg -∗
    (∀ (srv : Loc) (err : GoInterface),
        ((⌜srv = null⌝ ∗ Er err ∗ threadTok) ∨
          (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
            ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ⌜ReqOK ρ ∧ Pl γl⌝ ∗
              ((⌜rb = false⌝ ∗ Bt srv ρ E₀ γl) ∨ srvInitCheckOk srv (Bt srv ρ E₀ γl)))) -∗
        Φ (PairV #srv #err)) -∗
    WP (App (Val (@! NewServer)) (Val #cfg)) {{ Φ }})

/-- **`wal.Unsaved(lg, dir)`, then `NewServer`**: with the initial cluster at any answer, without it only when the member is
initialized, which is any answer but `(true, nil)`. -/
def unsavedStep (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    (∀ (u : Bool) (e : GoInterface),
      (newServerAt Er Bt Pl cv lg pl ReqOK true true ∧
        (⌜¬ (u = true ∧ e = GoInterface.nil)⌝ -∗ newServerAt Er Bt Pl cv lg pl ReqOK false true)) -∗ Φ (PairV #u #e)) -∗
    WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #(memberWalDir cv))) {{ Φ }})

/-- **The `NewServer` step** (see the file header): `wal.Exist(dir)`, then `NewServer`, or `wal.Unsaved` first at a `true`. -/
def nsStepE (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) : IProp GF :=
  iprop(noProxyEnv (hG := hG) -∗ threadTok -∗ ∀ Φ : val → IProp GF,
    (∀ rb : Bool, (newServerAt Er Bt Pl cv lg pl ReqOK true rb ∧ (⌜rb = true⌝ -∗ unsavedStep Er Bt Pl cv lg pl ReqOK)) -∗ Φ #rb) -∗
    WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(memberWalDir cv))) {{ Φ }})

omit package_sem client_sem v3rpc_sem in
/-- `memberCfg` with its rows is a server configuration of the member, with the initial cluster. -/
theorem srvCfgIs_member (cv : server.Config) (lg : Loc) (pl : List server.Peer) (cluster : Loc) (M : GMap GoString GoSlice)
    (pu cu : GoSlice) (fgp : Loc) (bch : Bool) (hf : fgp ≠ null) (hM : ∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name'))
    (hc : 0 ≤ sint.Z cv.CorruptCheckTime') :
    cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗ pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (gateI fgp) ∗ featureIs (gateI fgp) go!"CompactHashCheck" bch ∗
      featureIs (gateI fgp) go!"LeaseCheckpoint" false ⊢
    srvCfgIs (GF := GF) cv lg pl true (memberCfg cv lg cluster pu cu (gateI fgp)) := by
  iintro ⟨#Hc, #Hs, #Hpu, #Hcu, #Hg, #Hh, #Hl⟩
  iunfold srvCfgIs
  iexists SrvCfgOpts.ofMember cv, cluster, cv.Token', pu, cu, fgp, bch
  isplitr
  · ipureintro
    exact ⟨memberCfg_at cv lg cluster pu cu (gateI fgp), SrvCfgOpts.ofMember_ok cv, hf, hc⟩
  iframe Hpu Hcu Hg Hh Hl
  iunfold srvCfgCluster
  simp only [↓reduceIte]
  iexists M
  iframe Hc Hs
  ipureintro
  exact ⟨trivial, hM⟩

/-- `nsStepE` without `Unsaved` (our start code): `wal.Exist(dir)`, then `NewServer` with the initial cluster. -/
def nsStep1 (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) : IProp GF :=
  iprop(noProxyEnv (hG := hG) -∗ threadTok -∗ ∀ Φ : val → IProp GF,
    (∀ rb : Bool, newServerAt Er Bt Pl cv lg pl ReqOK true rb -∗ Φ #rb) -∗
    WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(memberWalDir cv))) {{ Φ }})

theorem nsStepE_to1 (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) :
    nsStepE (hG := hG) Er Bt Pl cv lg pl ReqOK ⊢ nsStep1 Er Bt Pl cv lg pl ReqOK := by
  iintro H
  iunfold nsStepE at H
  iunfold nsStep1
  iintro Hnp Htok %Φ HΦ
  iapply H $$ Hnp Htok
  iintro %rb H
  icases H with ⟨H, -⟩
  iapply HΦ $$ H

/-- **The old step from it**: `NewServer` at `memberCfg`, the error dropped. -/
theorem nsStep1_toB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (Γ : DistView) (au : Bool) (ReqOK : ReqNames → Prop) :
    nsStep1 (hG := hG) errNe Bt Pl cv lg pl ReqOK ⊢ MainLogger.nsStepB Bt Pl cv lg pl Γ au ReqOK := by
  iintro H
  iunfold MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨rfl, Hfgp, Hdom, Hct⟩ := Hsc
  iunfold nsStep1 at H
  ihave H := H $$ Hnp Htok
  have hwd : (memberCfg cv lg cluster pu cu (gateI fgp)).DedicatedWALDir' = memberWalDir cv := rfl
  rw [hwd]
  iapply H
  iintro %rb H
  iapply HΦe
  iintro %Φ HΦ
  iunfold newServerAt at H
  iapply H $$ []
  · iapply srvCfgIs_member cv lg pl cluster M pu cu fgp bch Hfgp Hdom Hct
    iframe Hclm Hsls Hpu Hcu Hfg Hfgc Hflc
  iintro %srv %err Hres
  iapply HΦ
  icases Hres with (⟨-, He, Htok⟩ | Hres)
  · ileft
    iframe He Htok
  iright
  iexact Hres

/-- **The old step is an instance** of `nsStepE`. -/
theorem nsStepE_toB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (Γ : DistView) (au : Bool) (ReqOK : ReqNames → Prop) :
    nsStepE (hG := hG) errNe Bt Pl cv lg pl ReqOK ⊢ MainLogger.nsStepB Bt Pl cv lg pl Γ au ReqOK :=
  (nsStepE_to1 _ _ _ _ _ _ _).trans (nsStep1_toB _ _ _ _ _ _ _ _)

/-- **The step from its parts**: `C`, what the member holds before `NewServer`; `Cs`, the same once `Exist` answered `true`. -/
theorem nsStepE_of (Er : GoInterface → IProp GF) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : server.Config) (lg : Loc) (pl : List server.Peer) (ReqOK : ReqNames → Prop) (C Cs : IProp GF)
    (hEx : C ⊢ ∀ Φ : val → IProp GF, (∀ rb : Bool, (C ∧ (⌜rb = true⌝ -∗ Cs)) -∗ Φ #rb) -∗
      WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(memberWalDir cv))) {{ Φ }})
    (hUn : Cs ⊢ ∀ Φ : val → IProp GF, (∀ (u : Bool) (e : GoInterface), C -∗ Φ (PairV #u #e)) -∗
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #(memberWalDir cv))) {{ Φ }})
    (hT : ∀ rb, C ⊢ newServerAt Er Bt Pl cv lg pl ReqOK true rb)
    (hF : C ⊢ newServerAt Er Bt Pl cv lg pl ReqOK false true) :
    C ⊢ ∀ Φ : val → IProp GF,
      (∀ rb : Bool, (newServerAt Er Bt Pl cv lg pl ReqOK true rb ∧ (⌜rb = true⌝ -∗ unsavedStep Er Bt Pl cv lg pl ReqOK)) -∗ Φ #rb) -∗
      WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(memberWalDir cv))) {{ Φ }} := by
  iintro HC %Φ HΦ
  iapply hEx $$ HC
  iintro %rb H
  iapply HΦ
  isplit
  · icases H with ⟨H, -⟩
    iapply hT rb $$ H
  iintro %hrb
  icases H with ⟨-, H⟩
  ihave H := H $$ %hrb
  iunfold unsavedStep
  iintro %Φu HΦu
  iapply hUn $$ H
  iintro %u %e HC
  iapply HΦu
  isplit
  · iapply hT true $$ HC
  iintro -
  iapply hF $$ HC

end server
end etcd_dist
end EtcdGrove
end Perennial
