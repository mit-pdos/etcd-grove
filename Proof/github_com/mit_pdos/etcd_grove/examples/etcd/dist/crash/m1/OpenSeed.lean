/- Lean-first (no Rocq counterpart). I-L, I-B. **The opener's first concrete call** (codex-1 stage-1 review, P0: "first
exhibit one call that seeds Pr and Last and survives Finalize"; ledger 2026-12-13, "the opener's first concrete call").

At `bootstrapBackend`'s first open (`bootstrapBackend.lean`, the `false, none` arm), after the apply names `γA` and the
boot backend's physical names `π0` are allocated:

* the batch lock's view-indexed resource is `Pr γB := srvPr γr k0 π0.ls` (`openSeedPr`): the lock's half of the I-L
  counter (the half `lsOwn_alloc` makes and the first start used to drop), at the boot-window arm of `restImg`;
* the private commit row is seeded INSIDE the open callback, at the callback's actual names `(i0, γB)` and
  `π := futPhys π0 γB`: the callback lends the lock generation's floor authority `srvLockQ π0.q π0.m0.1` to
  `srvFloor_seed` (`Last := srvFloorLast π0.q`, `Last D0`, the law at `Pr γB`, `Hk γB`) and then gives the same authority
  to the server's fresh-names update (`snap_create`'s), which puts it in the lock's `metaTMR` (`openSeed_at`,
  `openSeed_snapCreate`);
* the hooks' contract at `Pr`: `hooksOk_server_futR` with the certificate wand at every `Pr` (`lkCertW_frameTrue`) when
  the hooks certify nothing (`openSeed_hooksTrue`); a real `Hk` takes `hooksOk_server_futR`'s `hHs`/`hHk` (the save
  transfer, an interface hypothesis here);
* the call: `wp_openSeed` applies `storage.OpenBackend.spec` at these, in crash mode at the born store's payload
  `kbStageB c γf γb r`;
* `Finalize`: the open's post's commit invariant takes `Finalize`'s credit-free stage bump (`kbStageB_finalize`) with
  `Last Dc` and `Dc` unchanged (`openSeed_finalizeStage`, over `cmtInvKc_updKB_open`), and the lock side's `srvPr` stays
  in the boot window through `Finalize`'s bucket creations (`srvPr_bootWin_insert`).

Stated interface hypothesis (owners: Data/agy-1 and the hook certificate): the stage law `□ ∀ γB, liveStageR c γb γB P W
(Pk γB) (Pr γB) (Hk γB)`. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CmtUpdOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveAuL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- I-L. A first start's file input (`bkPreImage`: empty, or `meta` created empty) is in the boot window at every
tracked view. -/
theorem bootWinOk_rbData_pre (P : BParams) {D : Data} (h : bkImage.bkPreImage D) : bootWinOk (rbData P D) := by
  intro n _
  unfold bootBkOk
  rw [rbData_lookup]
  split
  · rcases h with rfl | rfl
    · left; exact GMap.lookup_empty n
    · by_cases e : go_etcd_io.etcd.server.v3.storage.schema.metaName = n
      · subst e; right; left; exact GMap.lookup_insert _ _ _
      · left; rw [GMap.lookup_insert_ne _ _ e]; exact GMap.lookup_empty n
  · left; rfl

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-L. **The server's lock resource at the boot backend's names**: `srvPr` at the lock's half of the I-L counter
`π0.ls` (`(futPhys π0 γB).ls = π0.ls`). -/
def openSeedPr (γr : ReadNames) (k0 : Nat) (π0 : ApplyPhys) (_γB : BNames) (v : GMap GoString BktData) : IProp GF :=
  srvPr γr k0 π0.ls v

/-- I-L. **`srvPr` in the first start's boot window**: the empty committed prefix (`srvRLogLb γr.raft []`), the lock's
counter half at `0`, nothing before the start, stored index `0`, and a boot-window view. -/
theorem srvPr_bootWin (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString BktData)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) (hv : bootWinOk v) :
    srvRLogLb (GF := GF) γr.raft [] ∗ monoNatAuthOwn γls (1 : Qp).half 0 ⊢ srvPr γr k0 γls v := by
  iintro ⟨#Hlb, Hls⟩
  iunfold srvPr
  iexists []
  iframe Hlb Hls
  ipureintro
  exact restImg_of_bootWin hpre hc0 hv

end defs

section seed
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-B. The born store's crash mode at the payload `kbStageB c γf γb r`. -/
def openSeedMd (c : DataNU) (γf γb : GName) (r : Option Nat) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) : BModeF HasLC.hasLC GF :=
  .crash (kbStageB c γf γb r) IC Out gic gout γt (gqOf γt) rfl (fun _ _ => inferInstance)

/-- I-L, I-B. The server's batch-lock resource at the boot backend's names (`bootstrapBackend`'s `Pk`). -/
abbrev openSeedPk (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (γB : BNames) : IProp GF :=
  batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB))

end seed

end Perennial.EtcdGrove.etcd_dist.Skel
