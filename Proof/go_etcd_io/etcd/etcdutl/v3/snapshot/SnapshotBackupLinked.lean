/- The endpoint's table fixes the same certificate used by Restore.
On success, publish the file and recover the server's actual image. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreDownloadedLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotEntryLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeSnapshotLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb Fs
open go_etcd_io.etcd.api.v3 etcd_dist
open _root_.Perennial.go_etcd_io.etcd.client.v3 (Config)
open go_etcd_io.etcd.client.v3.snapshot (SaveWithVersion)
open client

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
variable [GooseExts]

theorem Progress.weaken {accept accept' : Data → Nat → Prop} {digest : List w8 → List w8}
    {xs : List SnapshotRespC} {c : SnapshotRespC} (h : Progress accept digest xs c)
    (hw : ∀ D T, accept D T → accept' D T) : Progress accept' digest xs c := by
  refine ⟨h.1, ?_⟩
  intro hz hm
  obtain ⟨D, T, ha, hi⟩ := h.2 hz hm
  exact ⟨D, T, hw D T ha, hi⟩

theorem Saved.weaken {accept accept' : Data → Nat → Prop} {digest : List w8 → List w8}
    {xs : List SnapshotRespC} (h : Saved accept digest xs)
    (hw : ∀ D T, accept D T → accept' D T) : Saved accept' digest xs := by
  induction h with
  | nil => exact .nil
  | snoc _ hp ih => exact .snoc ih (hp.weaken hw)

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

/-- Weaken the image predicate while retaining the exact file and response history. -/
theorem savedAt.weaken (b : GoString) (j : Ino) {accept accept' : Data → Nat → Prop}
    (hw : ∀ D T, accept D T → accept' D T) (digest : List w8 → List w8)
    (vs : GoString) (γ : StreamNames) (xs : List SnapshotRespC) :
    savedAt (GF := GF) b j accept digest vs γ xs ⊢ savedAt b j accept' digest vs γ xs := by
  unfold savedAt
  iintro ⟨%src, %dst, %i, %m, %eof, %c, Hsrc, Hdst, Hm, Hb, #Heof, #Hend, %hs⟩
  iexists src, dst, i, m, eof, c
  iframe Hsrc Hdst Hm Hb Heof Hend
  ipureintro
  obtain ⟨hsrc, hdst, hsize, hcp, hsave, hv, hp, hn, hm, _⟩ := hs
  have hs' := hsave.weaken hw
  exact ⟨hsrc, hdst, hsize, hcp, hs', hv, hp.weaken hw, hn, hm, fun hz => hs'.restore hz hm⟩

variable [go_etcd_io.etcd.client.v3.snapshot.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj]
variable [ThreadBoundLe GF (2 ^ 30)]

open Net

/-- The precondition names the table at one endpoint. No response list,
matching condition or commitment witness is assumed at the client. -/
theorem SaveWithVersion.wp_backup [HasExt netExt] [NetProtoGS] [NetSlotGS]
    (lg : Loc) (cfg : Config) (ep : GoString)
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (hs ht : NamesH)
    (hb : NameOk b) (hpart : hs.cur !! (b ++ go!".part") = none) (hdb : ht.cur !! b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = []) (hp : ∀ b ∈ ep, passthroughByteOk b)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (hvalid : ∀ D T, accept D T → validImage D T)
    (digest : List w8 → List w8) (Svc : GrpcSvc GF)
    (hentry : Svc snapshotPath = some (snapshotEntry accept digest)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.snapshot ∗
      levelTok 0 ∗ clientCfgOk cfg [ep] ∗ zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      grpcAddrAt (Gg := hG.goose_globalGS) ep Svc ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ context.isContext ci cd ∗
      osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht }}
    (App (App (App (App (Val (@! SaveWithVersion)) (Val #(GoInterface.ok ci))) (Val #lg))
      (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err); levelTok 0 ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ osPathS R d (.own qd) j ∗
         osCallPerm (callKey R d) qc ∗
         ∃ (cid mid : w64) (D : Data) (T : Nat),
           restore.published b j cid mid digest vs D T ∗ ⌜accept D T⌝)) }} := by
  iintro %Φ ⟨#Hpkg, Htok, Hcfg, #Hlg, #Hname, #Haddr, Hctx, Hce, Hci,
    #Hi, #Hsi, Hd, Hc, Hs, Ht⟩ HΦ
  ihave #Hdesc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave Hreg := registered_snapshot ep Svc accept digest hentry $$ [$Hdesc $Haddr]
  wp_apply SaveWithVersion.wp_proof lg cfg ep d b R j qd qc hs ht hb hpart hdb ci V hu hp
    hclean hpath hfits cd accept digest pbSnapshotRequestT_reg pbSnapshotResponseT_reg
    (some (fun _ => downloaded accept digest)) $$ [Htok Hcfg Hreg Hctx Hce Hci Hd Hc Hs Ht]
    as %vs %err ⟨Htok, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Htok
  icases Hr with (He | ⟨He, Hd, Hc, %γ, %xs, Hsave⟩)
  · ileft; iexact He
  iright; iframe He Hd Hc
  ihave ⟨Hsave, #Hdone⟩ := savedAt.finish b j accept digest vs γ xs
    (fun _ => downloaded accept digest) $$ Hsave
  iunfold downloaded at Hdone
  icases Hdone with ⟨%cid, %mid, #Hdone⟩
  iunfold completed at Hdone
  icases Hdone with ⟨%ht, %D, %T, #HT, %hdata⟩
  ihave Hsave := savedAt.weaken b j hvalid digest vs γ xs $$ Hsave
  iexists cid, mid, D, T
  isplitl
  · unfold restore.published
    iexists γ, xs
    iframe Hsave HT
    ipureintro; exact ⟨ht, hvalid D T hdata.1, hdata.2⟩
  ipureintro; exact hdata.1

end Perennial.EtcdGrove.backend.SnapshotPipe
