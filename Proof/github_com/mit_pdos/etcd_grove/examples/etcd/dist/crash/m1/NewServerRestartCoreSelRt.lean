/- Lean-first (no Rocq counterpart).

**`NewServer` at a crash-aware restart: the proof** (theorem A M2, restart walk G3 piece 5, zeldovich-proving-3,
2026-12-11): `NewServer.wp_proofRCore : NewServer.specRCore` (`NewServerRestartCoreSpec.lean`). Its text is the plain
restart proof `NewServer.wp_proofRG` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerR.lean`) with d4-hsc P-NSR's
port to a crash-mode backend (`NewServer.wp_proofRLent`, branch `d4-hsc-nsr/2026-12-11`) merged in (a three-way merge of
the two over P-NSR's base), its lend replaced by the seams of `NewServerRestartCoreDefs.lean` (crash-dev v2; I-R, I-W,
I-B, I-S, I-CU):

* `bootstrap`'s contract is the abstract `bootContractRC` over the seam record `K : RestartSeam` at the server's link
  `srvLink γ ρ.lw`: no stopped image is read here;
* `restartFactsLaw` (`Hfacts`), run on `bootstrap`'s extra post, gives raft's state facts (`wal.stopImage`, the seed
  facts, `committedAtTerm`), raft's restart input `K.Pr`, the snapshot directory and counter, the install's ticket and
  the stop's directory row `K.RD`;
* raft's node: `NodeStartSpecRK γ id K.Sd K.Pr K.Qo` (`specRCore`'s premise at its own seam, member-start
  lead 19; at the seam's snapshot hook, lead 22, which is also the node's own-snapshot evidence `sdo`): the plain
  restart's post, with `K.Qo`;
* the backend: `boot_storageRM … (some i0)`, the error paths' close at the tag (`bootstrappedServer.Close.specTag`);
* the post: `srvBuiltRCL (some (K.modeAt s γrn.commit0))` (the snapshot rows `srvSnapOwnL`, the loop's WAL share `rnWalTokLK`),
  `srvStop.keepL … K.RD`, the stop's WAL token and `K.Qo`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVChainAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.clusterRestLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthKitPr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarmsObs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrNoGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHook
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterMirror
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublish
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCensus
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopReadFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageNonEmpty
public import Proof.go_etcd_io.raft.v3.DurableLogView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRtSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalViewKF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWindow
import Perennial.Golang.Theory.FloatRound

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

-- (copied from `NewServer.lean`: private there)
/-- (R2c-2) The compactor's disjunct, its pure part read without consuming it. -/
private theorem newServer_cmp_peek {a b : Prop} {Q : IProp GF} :
    iprop(⌜a⌝ ∨ ⌜b⌝ ∗ Q) ⊢ iprop(⌜a ∨ b⌝ ∗ (⌜a⌝ ∨ ⌜b⌝ ∗ Q)) := by
  iintro (%h | ⟨%h, HQ⟩)
  · isplitr
    · ipureintro; exact Or.inl h
    ileft; ipureintro; exact h
  · isplitr
    · ipureintro; exact Or.inr h
    iright; iframe HQ; ipureintro; exact h

/-- `a` and `b` copies of `P` are `a + b` (R-D1's readers, gathered for one retirement). -/
private theorem rep_join (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ([∗list] _x ∈ List.replicate b (), P) -∗
      [∗list] _x ∈ List.replicate (a + b) (), P := by
  iintro Ha Hb
  rw [← List.replicate_append_replicate]
  iapply BigSepL.bigSepL_append.2
  iframe Ha Hb

/-- `a` copies of `P` and one more are `a + 1`. -/
private theorem rep_cons1 (P : IProp GF) (a : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ P -∗ [∗list] _x ∈ List.replicate (a + 1) (), P := by
  iintro Ha H
  rw [List.replicate_succ]
  iapply BigSepL.bigSepL_cons.2
  iframe H Ha

/-- `a` copies of `P` are `b`, at `a = b` (the premise after the copies, so that `a` is known when
it is proved). -/
private theorem rep_cast (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ⌜a = b⌝ -∗ [∗list] _x ∈ List.replicate b (), P := by
  iintro H %h
  subst h
  iexact H

/-- (2026-11-27) A frame given back to a continuation: the continuation of a post `R ∗ Q` with `R` in hand is a
continuation of `Q` (`NewServer.specRCore`'s frame, after `bootstrap`'s contract returns it). -/
private theorem post_frame {α β : Type} (R : IProp GF) (Q Ψ : α → β → IProp GF) :
    ⊢ R -∗ (∀ a b, R ∗ Q a b -∗ Ψ a b) -∗ ∀ a b, Q a b -∗ Ψ a b := by
  iintro HR HΦ %a %b HQ
  iapply HΦ
  iframe

/-- `bootNewPool_hvV` at the mode tag `t` and installed `(Pr, Hk)`. -/
private theorem bootNewPoolM_hvV [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (γ : backend.BNames)
    (P : backend.BParams) (W Pk K : backend.BNames → IProp GF) (b : Loc) (D : backend.Data) (t : Option Fs.Ino)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootNewPoolM γ P W Pk K b D t Pr Hk ⊢ bootNewPoolM γ P W Pk K b D t Pr Hk ∗ backend.hvV γ (backend.hvWInit P D) := by
  unfold bootNewPoolM
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hfk, H13, H14⟩
  icases backend.fkCl_hvV_keep γ P D $$ Hfk with ⟨Hfk, #Hv⟩
  iframe
  iexact Hv

private theorem restImg_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    restImg { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 = restImg ρ.rd k0 := by
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩, -, -⟩ := hN
  funext A v
  unfold restImg srvImgModelOn kvLeases kvModel kvFold
  simp only [hR, h2, h3, h4, ht]

private theorem srvPr_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {γls : GName}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    srvPr (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γls = srvPr ρ.rd k0 γls := by
  funext v
  unfold srvPr
  rw [restImg_restartNames hR hN, hR]

private theorem ilCert_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 n0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    ilCert (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 n0 = ilCert ρ.rd k0 n0 := by
  funext v m
  unfold ilCert
  rw [restImg_restartNames hR hN, hR]

private theorem ilModel_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    ilModel { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 = ilModel ρ.rd k0 := by
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, -⟩ := hN
  funext A
  unfold ilModel srvImgModelOn kvLeases kvModel kvFold
  simp only [hR, h2, h3, h4]

private theorem writerLink_restartNames {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {L0 : TLink GF} {γil : GName}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    etcd_dist.Skel.writerLink (GF := GF) L0 { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γil =
      etcd_dist.Skel.writerLink L0 ρ.rd k0 γil := by
  unfold etcd_dist.Skel.writerLink ilTLink etcd_dist.Skel.restLinkAt ilLk ilRows ilReach
  congr 1
  funext π s
  have h := ilModel_restartNames (k0 := k0) hR hN
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, -⟩ := hN
  simp only [h, etcd_dist.Skel.batchMetaRows, crevOf, kvClaim, hR, h2, h3, h4]

/-- Four credits are `£ 4` (the lend law's). -/
private theorem lc4_of : ⊢ (£ 1 : IProp GF) -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗ £ 4 := by
  iintro H1 H2 H3 H4
  have e : (4 : Nat) = 1 + (1 + (1 + 1)) := rfl
  rw [e]
  iapply lc_split.2
  iframe H1
  iapply lc_split.2
  iframe H2
  iapply lc_split.2
  iframe H3 H4

end proof

end EtcdGrove
end Perennial
