/- Lean-first (no Rocq counterpart).

**The member-disk realization `ImgR.I` at a first start** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11; design
`notes/crash-dev/design.md` §2 "I-F, revised", §3, §7). `ImgR.I` (`FacadeImage.lean`) is the one realization of both
theorems (A's first class and the boot-only statement). Its disk at rest covers both of the facade's states. Here are
its laws for a generation that boots fresh:
* (1) `first` (`imgR_first`): the start's share gives the first generation's disk at `.fresh` (no WAL, the empty data
  directory, K1's `armU_nodeInv`) and its protocol state;
* (2) `boot` at `.fresh` (`imgR_bootFresh`): the unborn stores allocated, the member invariant at arm `U` with the boot
  thread's share, the vacancy armed; the keep is `keepFresh`, the code `codeFresh`;
* (3) `crash` of a fresh-booted generation (`imgR_freshCrash`): the member invariant's crash (`memberInvU_crash`) and,
  by its arm, the unborn stores' crash with the WAL's half (arm `U`) or with the store's mark (arm `R`, before any
  `Save`), into the disk at `.fresh` (K1's `armU_nodeInv`), raft's part through `nodeCrash` or its handover.
(5) `restCrash` is `imgR_restCrash` (`FacadeImage.lean`), for both states. The hypotheses are `FreshSpecs`'s fields
(K3 obligations, each with its Go and invariant).

The rows (the member's kept facts) ride the protocol state `ProtoP` at `.fresh` (`FreshSpecs.protoOut`/`protoIn`).

Defs tier: definitions, hypotheses and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs MemberDur walAbsCrash)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.etcd_dist.Robust (MemberDiskI memberRobustN memberPcRD memberPcR memberGenR)

/-! ## K1 glue (pure) -/

section pure
variable {P : Skel.Model.Params}

/-- **A stopped node recovered fresh is unborn** (I-F, I-B; the converse of K1's `armU_nodeInv`): `recover` is `fresh`
only when every read-back state of the WAL is blank (its sync mark within the history by `NodeInv.wf`; ledger
2026-12-11, "K1 reads an all-blank WAL history as fresh"), and `NodeInv` carries I-F and the received images' I-B. -/
theorem nodeInv_fresh_armU {C : List P.Ent} {w : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)}
    {d : Skel.Model.DataAbs P} (h : Skel.Model.NodeInv P ⟨C, w, d, none⟩)
    (hr : Skel.Model.recover P w d = some .fresh) :
    (w = .none ∨ ∃ md H m, w = .made md H m ∧ m ≤ H.length ∧ Skel.Model.allBlank P H) ∧ Skel.Model.IF P C w d ∧
      ∀ j D, d.snaps j = some D → Skel.Model.Img P C D ∧ j ≤ D.ci := by
  refine ⟨?_, h.iF, h.iBs⟩
  rcases w with _ | ⟨md, H, m⟩
  · exact .inl rfl
  · refine .inr ⟨md, H, m, rfl, h.wf md H m rfl, ?_⟩
    apply Classical.byContradiction; intro hnb
    have hne : H ≠ [] := by rintro rfl; exact hnb Skel.Model.allBlank_nil
    obtain ⟨τ, hl⟩ : ∃ τ, H.getLast? = some τ := by
      cases hl : H.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
      | some τ => exact ⟨τ, rfl⟩
    simp only [Skel.Model.recover, hl] at hr
    rw [if_neg hnb] at hr
    cases h' : Skel.Model.recoverD P τ d <;> simp [h'] at hr

end pure

/-- I-F. `IF` does not read the provenance. -/
theorem IF_of_stopped {P : Skel.Model.Params} {C : List P.Ent} {w : Skel.Model.WalAbsG P.Md (Skel.Model.RS P)}
    {d : Skel.Model.DataAbs P} (h : Skel.Model.IF P C w {d with prov := none}) : Skel.Model.IF P C w d := by
  cases w <;> exact h

/-- **A fresh disk's pure part from arm `U`'s** (I-F; K1's `armU_nodeInv`, and `RecRel` at `.fresh`): `diskI`'s pure
part at the stopped image (`stopped_image_of_nodeInv`), and the joint slice `WDOk` (arm `U`'s). -/
theorem diskFresh_of_armU [GooseExts] {GF : BundledGFunctors} (K : SkelK GF)
    (RecRel : MemberDur → Skel.Model.MemberDur K.P → Prop) (hrel : ∀ m, RecRel .fresh m ↔ m = .fresh)
    {C : List K.P.Ent} {w : WalAbs} {d : DA} (hU : K.armU C w d) :
    (Skel.Model.NodeInv K.P ⟨C, K.αw w, {K.αd d with prov := none}, none⟩ ∧ (K.αd d).ren = none ∧
      ∃ m, Skel.Model.recover K.P (K.αw w) (K.αd d) = some m ∧ RecRel .fresh m) ∧
    Skel.Model.WDOk (K.αw w) (K.αd d) := by
  obtain ⟨hw, hF, hs, hren, hwd⟩ := hU
  obtain ⟨hinv, hrec⟩ := Skel.Model.armU_nodeInv hw hF hs hren hwd
  exact ⟨⟨Skel.Model.stopped_image_of_nodeInv hinv, hren, .fresh, hrec, (hrel _).2 rfl⟩, hwd⟩

/-- **Arm `U`'s pure part from a fresh disk's** (I-F; `nodeInv_fresh_armU`, and `RecRel` at `.fresh`), at the stopped
image with the joint condition (ledger "T3 restart consumer"): `WDOk`, or a WAL with a record, which a fresh recovery
excludes (`R.NR`'s nonblank law). -/
theorem armU_of_diskFresh [GooseExts] {GF : BundledGFunctors} (K : SkelK GF)
    (RecRel : MemberDur → Skel.Model.MemberDur K.P → Prop) (hrel : ∀ m, RecRel .fresh m ↔ m = .fresh)
    {C : List K.P.Ent} {w : WalAbs} {d : DA}
    (h : Skel.Model.NodeInv K.P ⟨C, K.αw w, {K.αd d with prov := none}, none⟩ ∧ (K.αd d).ren = none ∧
      ∃ m, Skel.Model.recover K.P (K.αw w) (K.αd d) = some m ∧ RecRel .fresh m)
    (hj : Skel.Model.WDOk (K.αw w) (K.αd d) ∨ ¬ Skel.Model.allBlank K.P (Skel.Model.hist (K.αw w))) :
    K.armU C w d := by
  obtain ⟨hinv, hren, m, hm, hr⟩ := h
  have hm' : m = .fresh := (hrel m).1 hr
  subst hm'
  rw [← Skel.Model.recover_without_provenance] at hm
  obtain ⟨hw, hF, hs⟩ := nodeInv_fresh_armU hinv hm
  refine ⟨hw, IF_of_stopped hF, hs, hren, ?_⟩
  rcases hj with hwd | hnb
  · exact hwd
  · exfalso; apply hnb
    rcases hw with hw | ⟨md, H, m, hw, -, hb⟩
    · rw [hw]; exact Skel.Model.allBlank_nil
    · rw [hw]; exact hb

/-! ## The member invariant's allocation and crash -/

section member
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **Allocating the member invariant at arm `U`** (I-F; `bootstrap`'s start, `bootstrap.go:52`): the member's halves of
the two abstract states, the committed-log lower bound, the empty receipts' authority and raft's part, at an I-F state. -/
theorem memberInvU_allocU (K : SkelK GF) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName)
    (w : WalAbs) (d : DA) (Cl : List K.P.Ent) (h : K.armU Cl w d) (E : CoPset) :
    ⊢ walAbsU (GF := GF) γw (1 : Qp).half w -∗ dataAbsU γd qQ d -∗ K.Clb Cl -∗
      ghostMapAuth γa 1 (∅ : GMap Nat Unit) -∗ FU -∗ (memberRaftU cl id ∗ RU) ={E}=∗
      memberInvU K RH WH RU FU cl id γw γd γc γt γa := by
  iintro Hw Hd HC Ha Hfu Hr
  unfold memberInvU
  iapply inv_alloc
  inext
  ileft
  iexists w, d, Cl
  iframe Hw Hd HC Ha Hfu Hr
  ipureintro; exact h

/-- **The member invariant's crash** (I-F, I-B, I-S; design §2-§3): with the generation's `crashed`, the crash
handler's token `γt` and one later credit, the invariant gives up its body (arm `U`'s or arm `R`'s, its receipts
dropped; arm `U`'s `FU` given to the crash, I-F, D3-13) and is left at its crashed side. A second token is refuted (`token_exclusive`). -/
theorem memberInvU_crash (K : SkelK GF) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) :
    ⊢ memberInvU K RH WH RU FU cl id γw γd γc γt γa -∗ token (GF := GF) γt -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) -∗ £ 1 ={⊤}=∗
      (∃ (w : WalAbs) (d : DA) (Cl : List K.P.Ent), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ K.Clb Cl ∗
        ⌜K.armU Cl w d⌝ ∗ FU ∗ (memberRaftU cl id ∗ RU)) ∨
      (∃ (d : DA) (A : GMap Nat Unit) (Cl : List K.P.Ent), dataAbsU γd (1 : Qp).half d ∗ K.Clb Cl ∗
        ⌜Skel.Model.MOk Cl (K.αd d) A.domList⌝ ∗ WH ∗ ((memberRaftU cl id ∗ RU) ∨ RH)) := by
  iintro #Hmi Ht #Hcr Hlc
  unfold memberInvU
  imod inv_acc (show (↑memberUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (⟨%w, %d, %Cl, Hw, Hd, HC, %hU, -, Hfu, Hr⟩ | ⟨%d, %A, %Cl, Hd, -, -, HC, %hM, Hwh, -, Hr⟩ | ⟨-, Ht2⟩)
  · imod Hclose $$ [Ht] with -
    · inext; iright; iright; iframe Hcr Ht
    imodintro
    ileft
    iexists w, d, Cl
    iframe Hw Hd HC Hfu Hr
    ipureintro; exact hU
  · imod Hclose $$ [Ht] with -
    · inext; iright; iright; iframe Hcr Ht
    imodintro
    iright
    iexists d, A, Cl
    iframe Hd HC Hwh Hr
    ipureintro; exact hM
  · iexfalso; iapply token_exclusive $$ Ht Ht2

/-- **Raft's part of an unborn member through a crash** (I-R; raft's `nodeCrash`, `InvNodeRule.lean:964`): raft's
initial state stays, the arm's crash token gives the vacancy back. -/
theorem memberRaftU_crash (cl : Cluster) (id : w64) :
    ⊢ isCluster (GF := GF) cl srvClusterN -∗ crashed (hC := hG.goose_localGS.goose_crashGS) -∗
      memberRaftU cl id ={⊤}=∗ raftState cl id RaftState.init ∗ nodeVacant cl id := by
  iintro #Hcl #Hcr Hr
  iunfold memberRaftU at Hr
  icases Hr with ⟨Hrs, %x, Htok⟩
  imod nodeCrash cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  imodintro
  iframe Hrs Hvac

end member

/-! ## Pure definitions of the fresh path -/

/-- **The data directory a first start finds** (I-B; `bootstrap.go:302-345` on an empty data directory): no backend,
nothing pending, no received image, no rename. -/
def DA.fresh [GooseExts] : DA := ⟨.none, .none, ∅, .none, .none⟩

/-- **What a crash does to the data directory at a boot stage's payload** (I-B, I-F; shape S2 before any `Save`: the
store's abstract state `d` is frozen at the open and the backend's payload is the boot stage, by the open's certificate,
`bootCert.law`; `tx.go:615-624`, `bootstrap.go:322-345`): the received images are kept, no rename is in flight
(`OpenSnapshotBackend` never runs at boot), no backend is a renamed image (`prov = none`: neither rename runs before a
`Save`, D13 needs a saved snapshot record and D14 `Start`; ledger amendment 4 to the prov entry), and every backend the
crash leaves is a boot stage (a commit of the payload) or one the frozen state holds. -/
def dataCrashP [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (d d' : DA) : Prop :=
  (K.αd d').snaps = (K.αd d).snaps ∧ (K.αd d').ren = .none ∧ (K.αd d').prov = .none ∧
    ∀ D, Skel.Model.durOut K.P (K.αd d') D → Skel.Model.bootStage K.P D ∨ Skel.Model.durOut K.P (K.αd d) D

/-- **What a crash does to the data directory before `Finalize`** (I-F, D3-13, lead 2026-12-11; `dataCrashP` split by
`Finalize`'s stage): as `dataCrashP`, but every backend the crash leaves that the frozen state does not hold is
pre-`Create` (`preCreate`), not only a boot stage. Before `Finalize` (`bootstrap.go:126`, which runs after `wal.Create`,
`:118`, and before `NewServer`'s constructors, `server/auth/store.go:998-1020`) the payload holds only
`bootstrapBackend`'s meta bucket (`bootstrap.go:322-345`). `FreshSpecs.crashU` gives it, at arm `U`, whose `FU`
(`DataUI.preFinU`) the data store's crash takes as evidence that `Finalize` has not run. -/
def dataCrashPU [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (d d' : DA) : Prop :=
  (K.αd d').snaps = (K.αd d).snaps ∧ (K.αd d').ren = .none ∧ (K.αd d').prov = .none ∧
    ∀ D, Skel.Model.durOut K.P (K.αd d') D → Skel.Model.preCreate K.P D ∨ Skel.Model.durOut K.P (K.αd d) D

/-- (K1, through the maps) **I-F through a crash before the WAL's creation** (I-F; K1's `IF_crash` at S2's payload:
`IF`, `preCreate`, `bootStage_img`, `walAbsCrashG` of an unborn WAL): arm `U`'s pure part carries to the crash
successors, the data's crash before `Finalize` (`dataCrashPU`). -/
abbrev IF_crashU.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ Cl w w' d d', K.armU Cl w d → walAbsCrash w w' → dataCrashPU K d d' → K.armU Cl w' d'

/-- (K1, through the maps) **I-F after the WAL's creation, before any `Save`, through a crash** (I-F, I-B; K1: `MOk`'s
`DataOk`, `bootStage_img`, `IF` at an unsaved WAL, with `αw` of `made md [] 0` unsaved at sync mark 0): arm `R`'s
slice predicate gives arm `U`'s pure part at the created WAL beside the crash successor of the data. -/
abbrev IF_crashR.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ Cl (A : List Nat) d d' md, Skel.Model.MOk Cl (K.αd d) A → dataCrashP K d d' → K.armU Cl (.made md [] 0) d'

/-! ## The hypotheses of the fresh path (K3 obligations) -/

section hyps

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The fresh path's K3 obligations for member `i`** (each with its Go and invariant):
* `rowsP`: the rows are persistent facts (config.go:300-352);
* `relFresh` (K3, `RecRel`): the facade's `.fresh` is K1's `fresh` and only it;
* `clEq`, `idEq`: the realization's raft names are member `i`'s (I-R; `memberClD`, `memberIdD`);
* `whEq`: the store's mark arm `R` holds is the unborn WAL store's `walHandedU` (`BootFreshWalk.walCreate_member` deposits
  it; law (4) uses it);
* `first` (I-R, I-W, I-B; `memberFirst_of_share.law`'s shape, `MemberCrashBoot.lean`, proved today for the slot as
  `memberFirst_of_share_law_holds`; the stores' first representation on the machine's empty directories,
  `ServerStart`): the start's share and the file start give the cluster's and address facts, the empty directories at
  rest, the empty committed log's bound and the protocol state at `.fresh`;
* `ifFirst` (K1, through the maps: `IF` at `none` is vacuous over no backend, `αw none = none`, `αd` of the empty
  directory empty): arm `U`'s pure part at the first start;
* `protoOut`, `protoIn` (I-R): the protocol state at `.fresh` is raft's initial state, the vacancy, a registry and the
  rows (persistent);
* `alloc` (Tasks 1-2; I-W, I-B; design §3 "the unborn representation"): the directories at rest give the unborn stores,
  the client's halves of their abstract states and their pre-handover parts (`PreW`, `PreD`), the data store's
  `preFinU` (I-F, D3-13: `Finalize` has not run; into arm `U`), at a mask holding the
  file system's shared-mode invariant (`Fs.osShN`: the data store's `dataSpine_excl`, `robust/DataBootF.lean:349`, data
  helper's finding on D7);
* `preT`, `preRT`: the pre-handover parts are timeless (a store's, raft's exclusive token; the crash opens the
  handover cell with no credit in its pre-handover arm);
* `crashU`, `crashR` (Tasks 1-2; I-W, I-B; `wal.go:1521-1533`, `wal.go:269-283`, `tx.go:615-624`): the unborn stores'
  crash, given their pre-handover parts (the stores were not handed to their live representations, so no `Save` and no
  apply ran: `raft.go:252-276` run only in the goroutine `Start` starts, `server.go:601`, `:805`, `raft.go:182`, after
  `fresh_handover`; the data store's commits before it are `NewServer`'s constructors' at the boot stage, ci 0), with
  the WAL's half and the data store's `preFinU` (before `Create`'s commit; one conjunct per store: `walAbsCrash`, and
  `dataCrashPU`, the crash before `Finalize`: a pre-`Create` backend, I-F, D3-13) or with the store's mark (after it:
  the WAL survives as `made md [] 0`; `dataCrashP`);
* `crashRS` (I-W, I-B, I-R; `crashR` after `StartNode`, before `Start`): the same crash, with raft's mark `RH L γw γs` and
  its pre-handover part `PreR L γs`, also gives raft's initial state and the vacancy (nothing of raft is durable before
  the first `Ready`'s `Save`, `raft.go:276`, which runs only after `Start`). One obligation for both of the windows
  `newRaftNode` has (`bootstrap.go:677-692`): before the durability's allocation raft's state is the lender's
  (`rnFreshLendK`'s `Qr`), after it the WAL store holds raft's durable invariant (`walU.histLend.law`'s closing:
  `rnDurInvK`, its token, the node's crash token) and its crash is `rnDurK_crash_fresh`
  (`D/crash/MemberFirstFT.lean:41`). Which window is the realization's to record (in `PreR L γs`, e.g. an invariant
  the lend's closing moves); the credits are the realization's to split (four: data 1-2, then the WAL's one or the
  lender's two);
* `ifCrashU`, `ifCrashR` (K1, through the maps): I-F through those crashes;
* `runAlloc` (I-N, I-B; facade finding F3, 2026-12-11; row G2): each generation's boot allocates the generation's
  per-run exclusive parts (`Run`) from the cluster's facts and the rows (a fresh request-id key at the cluster's maps,
  inside `idClusterInv`; a fresh store log). `first` does not carry them: the start's share's copies (key 0's entry,
  `idWaitTokAt`, `newServerStoreFreshA`, the `cok`/`rev`/`reg` maps) are dropped, as no law could give them back after
  a crash.
(Until 2026-12-11 a field `rh` turned raft's mark `RH` into `raftState … init` at a crash. It was false for theorem A
(risk 4: `raftOpen` mints `RH` at a restart's state), and is gone: a crash before the handover refutes the mark (`RHf`),
one after it goes through `protoCrash` like a restart's.) -/
structure FreshSpecs (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (lm : lease.Mode := .none) :
    Prop where
  rowsP : ∀ L, Persistent (R.rows L)
  relFresh : ∀ m, R.RecRel .fresh m ↔ m = .fresh
  /-- (I-S; ledger "T3 restart consumer") the non-return witness names a WAL with a record (`ImgR.Specs.nrBlank`). -/
  nrBlank : ∀ L w, R.RestW L w ∗ R.NR L w ⊢ R.RestW L w ∗ ⌜¬ Skel.Model.allBlank R.K.P (Skel.Model.hist (R.K.αw w))⌝
  clEq : R.cl = (memberClD c d bl).γ.cl
  idEq : R.id = memberIdD d i
  whEq : ∀ L γw, (R.FW L).walHandedU γw = R.WH L γw
  first : ∀ (Addr : IProp etcdDistGF) (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberShareD c lm d (distPs d) (distCtxs d) bl i Addr -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
      (memberNamesShare (c.ls (memberIdD d i)) (c.au (memberIdD d i)) ∗ spRight c.γk (memberIdD d i)) ∗
      memberDistFacts c d bl i Addr ∗ R.RestW (atCtx L) .none ∗ R.RestD (atCtx L) .none DA.fresh ∗ R.K.Clb [] ∗
      R.ProtoP (atCtx L) .fresh)
  ifFirst : R.K.armU [] .none DA.fresh
  protoOut : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.ProtoP L .fresh ={E}=∗ raftState R.cl R.id RaftState.init ∗ nodeVacant R.cl R.id ∗
      (∃ γr : GName, ghostMapAuth γr 1 (∅ : GMap Loc MemStorNamesRec)) ∗ R.rows L)
  protoIn : ∀ (L L' : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.rows L -∗ raftState R.cl R.id RaftState.init -∗ nodeVacant R.cl R.id ={⊤}=∗ R.ProtoP L' .fresh)
  alloc : ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
    -- (ledger 5a7ca5fb6d3; audit #92 7653374664) only an unborn member is allocated: arm `U`'s pure part;
    -- carries `R.K.Clb C` (from `diskI`, #92 7664315563) so `DataBorn`'s `dataOpenB` can allocate `dsKBF`
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ R.RestW L w -∗ R.RestD L w dd ={E}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (R.FW L).walProbeU γw ∗ (R.FW L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗ (R.FD L).isDataStoreU γd ∗ (R.FD L).dataInvU γd ∗
        R.PreW L γw ∗ R.PreD L γd ∗ R.U L γw ∗ (R.FD L).preFinU γd)
  preT : ∀ L γw γd, Timeless (R.PreW L γw) ∧ Timeless (R.PreD L γd)
  preRT : ∀ L γs, Timeless (R.PreR L γs)
  crashU : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (w : WalAbs) (dd : DA),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ (R.FW L).walInvU γw -∗ (R.FD L).dataInvU γd -∗ R.PreW L γw -∗ R.PreD L γd -∗ R.U L γw -∗
      (R.FD L).preFinU γd -∗ walAbsU γw (1 : Qp).half w -∗ dataAbsU γd q dd -∗ £ 4 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (w' : WalAbs) (d' : DA) (C' : List R.K.P.Ent),
        R.K.Clb C' ∗ ⌜R.K.armU C' w' d'⌝ ∗ R.RestW L' w' ∗ R.RestD L' w' d')
  crashR : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (dd : DA)
      (C : List R.K.P.Ent) (A : List Nat),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    Skel.Model.MOk C (R.K.αd dd) A →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ (R.FW L).walInvU γw -∗ (R.FD L).dataInvU γd -∗ R.PreW L γw -∗ R.PreD L γd -∗ R.WH L γw -∗ R.U L γw -∗
      dataAbsU γd q dd -∗ £ 4 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA) (C' : List R.K.P.Ent),
        R.K.Clb C' ∗ ⌜R.K.armU C' (.made md [] 0) d'⌝ ∗
        R.RestW L' (.made md [] 0) ∗ R.RestD L' (.made md [] 0) d')
  crashRS : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd γs : GName) (q : Qp) (dd : DA)
      (C : List R.K.P.Ent) (A : List Nat),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    Skel.Model.MOk C (R.K.αd dd) A →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ (R.FW L).walInvU γw -∗ (R.FD L).dataInvU γd -∗ R.PreW L γw -∗ R.PreD L γd -∗ R.WH L γw -∗
      dataAbsU γd q dd -∗ R.RH L γw γs -∗ R.PreR L γs -∗ token (GF := etcdDistGF) γs -∗ isCluster R.cl srvClusterN -∗ £ 4 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA) (C' : List R.K.P.Ent),
        R.K.Clb C' ∗ ⌜R.K.armU C' (.made md [] 0) d'⌝ ∗
        R.RestW L' (.made md [] 0) ∗ R.RestD L' (.made md [] 0) d' ∗
        raftState R.cl R.id RaftState.init ∗ nodeVacant R.cl R.id)
  ifCrashU : IF_crashU.law R.K
  ifCrashR : IF_crashR.law R.K
  runAlloc : ∀ (L : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      R.rows L ={⊤ \ ↑Robust.memberRobustN}=∗ R.Run L)

/-- (K3, the hand-off inside `FreshSpecs.first`'s proof; facade finding F3, 2026-12-11; I-N, I-S; `server.go:328`
`idutil.NewGenerator` at the member's prefix, `bootstrap.go:252` `snap.New` at the member's snapshot directory) **The
start's per-member ghost parts go to the data directory's first at-rest representation**: from the files' part `RD0 L`
(the data helper's, the empty data directory on the machine), the member's request-id prefix token (`idPfxTok`,
`idutil/Defs.lean:569`; its invariant `idPfxInv` rides `RestD` across crashes, R1) and the snapshot directory's empty
receipts' authority at the member's `snapLoc` (the start's `memberSlice`, `etcdstart/AllocN.lean:253`), the data
directory at rest at `DA.fresh`; (I-S; WAL lead 50) and the member's floor registry's empty authority (`c.fr id`,
`memberShareD`'s), which the first rest registers its floor in. The facade helper's proof of `first` applies it to the start's share; the data helper
proves it. Not a field of `FreshSpecs`. -/
abbrev facade_restFirst.law (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (RD0 : GooseLocalGS etcdDistGF → IProp etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ RD0 L -∗ idPfxTok (memberClD c d bl).gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) -∗
      (∃ γsd : GName, ⌜(memberClD c d bl).γ.snapLoc (memberIdD d i) = some γsd⌝ ∗
        ghostMapAuth γsd 1 (∅ : GMap w64 Unit)) -∗
      ghostMapAuth (c.fr (memberIdD d i)) 1 (∅ : GMap GName Unit) ={⊤}=∗
      R.RestD (atCtx L) .none DA.fresh)

end hyps

/-- The file system's shared-mode invariant is in the boot law's mask (`CompLaws.lean`'s `osShN_sub_robustMask`). -/
theorem osShN_sub_robustMaskF : (↑Fs.osShN : CoPset) ⊆ ⊤ \ ↑Robust.memberRobustN := by
  unfold Fs.osShN Robust.memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "osfsShared" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

/-! ## The laws at a first start -/

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
  (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- **(2) boot at `.fresh`** (I-F, I-R; `bootstrap.go:52`): arm `U`'s pure part from the disk (`armU_of_diskFresh`), the
protocol state opened (`protoOut`), the stores allocated from the directories at rest (`alloc`), the data's half split
into the member invariant's and the boot thread's quarters, the tokens and the receipts' authority allocated, the
vacancy armed (raft's `nodeVacant_arm`: the arm's vacancy to the code for `StartNode`, its crash token to the member
invariant), and the member invariant allocated at arm `U` (`memberInvU_allocU`). -/
theorem imgR_bootFresh {lm : lease.Mode} (h : FreshSpecs R c d bl i lm) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      nodeBootG (memberClD c d bl).γ.cl srvClusterN (memberClD c d bl).ps (memberClD c d bl).ctxs (memberIdD d i)
        (memberClD c d bl).bl -∗
      (ImgR.I R).disk γm L .fresh -∗ (ImgR.I R).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑Robust.memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (ImgR.I R).code γm L .fresh ∗ (ImgR.I R).keep γm L) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  haveI := h.rowsP L
  simp only [ImgR.I]
  iintro #Hpp #Hcf #Hnb Hd Hp Hlc Hnc
  iunfold diskI at Hd
  icases Hd with ⟨%w, %dd, %C, %hn, Hj, #HC, HRw, HRd⟩
  ihave Hj : R.RestW L w ∗ ⌜Skel.Model.WDOk (R.K.αw w) (R.K.αd dd) ∨
      ¬ Skel.Model.allBlank R.K.P (Skel.Model.hist (R.K.αw w))⌝ $$ [Hj HRw]
  · icases Hj with (%hwd | Hn)
    · iframe HRw; ipureintro; exact .inl hwd
    · icases h.nrBlank L w $$ [HRw Hn] with ⟨HRw, %hb⟩
      · iframe HRw Hn
      iframe HRw; ipureintro; exact .inr hb
  icases Hj with ⟨HRw, %hj⟩
  have hU : R.K.armU C w dd := armU_of_diskFresh R.K R.RecRel h.relFresh hn hj
  ihave #Hcl : isCluster R.cl srvClusterN $$ []
  · rw [h.clEq]
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  imod h.protoOut L (⊤ \ ↑Robust.memberRobustN) $$ Hp with ⟨Hrs, Hvac, ⟨%γr, Hreg⟩, #Hrows⟩
  imod h.runAlloc L $$ Hcf Hrows with Hrun
  imod h.alloc L w dd (⊤ \ ↑Robust.memberRobustN) osShN_sub_robustMaskF C hU $$ HC HRw HRd
    with ⟨%γw, %γd, Hwa, Hws, Hwi, Hda, Hds, Hdi, HPw, HPd, HU, Hpf⟩
  icases (dataAbsU_half_quarters γd dd).1 $$ Hda with ⟨Hd1, Hd2⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γc, Hc⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γt, Ht⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Nat) (V := Unit)) with ⟨%γa, Ha⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Hth⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γp, Htp⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γl, Htl⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γs, Hts⟩
  ihave Hcellu : |={⊤ \ ↑Robust.memberRobustN}=> freshCell R L γw γd γa γh γp γl γs $$ [HPw HPd Htp]
  · iunfold freshCell; iapply inv_alloc; inext; ileft; iframe HPw HPd; ileft; iexact Htp
  imod Hcellu with #Hcell
  imod nodeVacant_arm R.cl R.id (⊤ \ ↑Robust.memberRobustN) $$ Hvac with ⟨%x, HvA, Htok⟩
  imod memberInvU_allocU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa
      w dd C hU (⊤ \ ↑Robust.memberRobustN) $$ Hwa Hd1 HC Ha Hpf [Hrs Htok HU] with #Hmi
  · iframe HU; iunfold memberRaftU; iframe Hrs; iexists x; iexact Htok
  imodintro
  iframe Hnc
  isplitl [Hws Hds Hd2 Hc HvA Hreg Hth Hts Hrun]
  · simp only [codeI]; iunfold codeFresh
    iexists γw, γd, γc, γt, γa, γh, γp, γl, γs, γr, x, dd
    iframe Hws Hds Hmi HvA Hreg Hrows Hcell Hth Hts Hrun
    iunfold bootPreU; iframe Hd2 Hc
  · iunfold keepI; iright; iunfold keepFresh
    iexists γw, γd, γc, γt, γa, γh, γp, γl, γs
    iframe Hmi Ht Hwi Hdi Hrows Hcl Hcell Htl

/-- **(3) crash of a generation booted fresh** (I-F, I-W, I-B, I-R, I-S; design §2-§3). The handover cell
(`freshCell`), opened with no credit, says where the generation was:
* pre-handover (before `Start`: no `Save`, no apply): its pre-handover parts (timeless, `preT`, `preRT`) and the
  StartNode token `γp` or raft's pre-handover part `PreR`. The member invariant's crash (`memberInvU_crash`, one
  credit) gives its body, and by its arm:
  - arm `U` (before `Create`'s commit): the stores' crash with the WAL's half (`crashU`, four credits), I-F carried by
    `ifCrashU`; raft's part through `nodeCrash` (`memberRaftU_crash`);
  - arm `R` (after it): the stores' crash with the WAL store's mark (`crashR`: the WAL survives created), arm `U`'s pure
    part at the created WAL from the slice predicate (`ifCrashR`); raft's part is `memberRaftU` (through `nodeCrash`)
    or, after `StartNode`, `RHf`, whose token `γp` leaves the cell holding `PreR` (`crashRS`: the stores and raft
    together);
  the next generation's disk is at `.fresh` (K1's `armU_nodeInv`, `diskFresh_of_armU`), its protocol state from
  `protoIn`;
* live (from `Start` on: the WAL's and the data's live keeps, one credit to take them out): the restart's
  crash, `ImgR.runCrash.law` (`imgR_runCrash`: `member_crash`, `recover_ok`, `protoCrash`, `restTransfer`; one credit),
  whose disk is at
  `.fresh` if no `Save` ran and at an image otherwise. -/
theorem imgR_freshCrash {lm : lease.Mode} (h : FreshSpecs R c d bl i lm) (hRun : ImgR.runCrash.law R etcdCQ) :
    ImgR.freshCrash.law R etcdCQ := by
  intro L L' V' γm hL hL'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  haveI := h.rowsP L
  iintro Hk Hlc #Hcr Hrest Hid Hos
  iunfold keepFresh at Hk
  icases Hk with ⟨%γw, %γd, %γc, %γt, %γa, %γh, %γp, %γl, %γs, #Hmi, Ht, Hwi, Hdi, #Hcell, Htl, #Hrows, #Hcl⟩
  iunfold freshCell at Hcell
  imod inv_acc (show (↑freshCellN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hcell with ⟨Hc, Hclose⟩
  icases Hc with (⟨HPw, HPd, Hrp⟩ | Hlive | ⟨-, Htl2⟩)
  · -- pre-handover
    haveI := (h.preT L γw γd).1
    haveI := (h.preT L γw γd).2
    haveI := h.preRT L γs
    imod HPw
    imod HPd
    imod Hrp
    imod Hclose $$ [Htl] with -
    · inext; iright; iright; iframe Hcr Htl
    icases (lc_split (n := 1) (m := 4)).1 $$ Hlc with ⟨Hl1, Hl4⟩
    imod memberInvU_crash R.K _ _ _ _ R.cl R.id γw γd γc γt γa $$ Hmi Ht Hcr Hl1
      with (⟨%w, %dd, %C, Hw, Hd, #HC, %hU, Hpf, Hr⟩ | ⟨%dd, %A, %C, Hd, #HC, %hM, Hwh, Hr⟩)
    · icases Hr with ⟨Hr, HU⟩
      imod h.crashU L L' V' γw γd qQ w dd hL hL' C hU $$ HC Hwi Hdi HPw HPd HU Hpf Hw Hd Hl4 Hcr Hrest Hid Hos
        with ⟨%w', %d', %C', #HC', %hU', Hw', Hd'⟩
      imod memberRaftU_crash R.cl R.id $$ Hcl Hcr Hr with ⟨Hrs, Hvac⟩
      imod h.protoIn L L' $$ Hrows Hrs Hvac with Hp
      imodintro
      iexists γm, MemberDur.fresh
      iframe Hp
      iunfold diskI
      iexists w', d', C'
      iframe HC' Hw' Hd'
      have hD := diskFresh_of_armU R.K R.RecRel h.relFresh hU'
      isplitl []
      · ipureintro; exact hD.1
      · ileft; ipureintro; exact hD.2
    · ihave Hcases : |={⊤}=> ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA) (C' : List R.K.P.Ent),
          R.K.Clb C' ∗ ⌜R.K.armU C' (.made md [] 0) d'⌝ ∗
          R.RestW L' (.made md [] 0) ∗ R.RestD L' (.made md [] 0) d' ∗ raftState R.cl R.id RaftState.init ∗ nodeVacant R.cl R.id
          $$ [Hwi Hdi HPw HPd Hwh Hd Hl4 Hrest Hid Hos Hr Hrp]
      · icases Hr with (Hr | Hr)
        · -- `StartNode` has not run: the stores' crash (the WAL unlent, `U`), raft's part through `nodeCrash`
          icases Hr with ⟨Hr, HU⟩
          imod h.crashR L L' V' γw γd (1 : Qp).half dd C A.domList hL hL' hM
              $$ HC Hwi Hdi HPw HPd Hwh HU Hd Hl4 Hcr Hrest Hid Hos
            with ⟨%md, %d', %C', #HC', %hU', Hw', Hd'⟩
          imod memberRaftU_crash R.cl R.id $$ Hcl Hcr Hr with ⟨Hrs, Hvac⟩
          imodintro
          iexists md, d', C'
          iframe HC' Hw' Hd' Hrs Hvac
          ipureintro; exact hU'
        · -- after `StartNode`: the cell holds `PreR` (its `γp` is the mark's)
          iunfold RHf at Hr
          icases Hr with ⟨Hrh, Htp2⟩
          icases Hrp with (Htp | ⟨HpR, Hts⟩)
          · iexfalso; iapply token_exclusive $$ Htp Htp2
          · iapply h.crashRS L L' V' γw γd γs (1 : Qp).half dd C A.domList hL hL' hM
              $$ HC Hwi Hdi HPw HPd Hwh Hd Hrh HpR Hts Hcl Hl4 Hcr Hrest Hid Hos
      imod Hcases with ⟨%md, %d', %C', #HC', %hU', Hw', Hd', Hrs, Hvac⟩
      imod h.protoIn L L' $$ Hrows Hrs Hvac with Hp
      imodintro
      iexists γm, MemberDur.fresh
      iframe Hp
      iunfold diskI
      iexists (.made md [] 0), d', C'
      iframe HC' Hw' Hd'
      have hD := diskFresh_of_armU R.K R.RecRel h.relFresh hU'
      isplitl []
      · ipureintro; exact hD.1
      · ileft; ipureintro; exact hD.2
  · -- live: the WAL's and the data's live keeps
    icases (lc_split (n := 1) (m := 4)).1 $$ Hlc with ⟨Hl1, Hl4⟩
    -- (W77) 4 = 1 (`protoCrash`, `hRun`) + 1 (the WAL keep's, `ImgR.walCrash`) + 2 unused
    icases (lc_split (n := 1) (m := 3)).1 $$ Hl4 with ⟨Hl2, Hl3⟩
    icases (lc_split (n := 1) (m := 2)).1 $$ Hl3 with ⟨HlW, -⟩
    imod lc_fupd_elim_later $$ Hl1 Hlive with Hlive
    icases Hlive with ⟨%γf, %WK, %tokW, %DS, %tokD, %hsp, HWK, HDS, HtW, HtD, #H0, -⟩
    obtain ⟨hWKp, hDSp, hW, hD⟩ := hsp
    haveI := hWKp
    haveI := hDSp
    imod Hclose $$ [Htl] with -
    · inext; iright; iright; iframe Hcr Htl
    ihave HtW1 : iprop(£ 1 ∗ tokW) $$ [HlW HtW]
    · iframe HlW HtW
    iapply hRun L L' V' γm (RHf R L γw γp γs) (R.U L γw) ((R.FD L).preFinU γd) γw γs hL hL'
      (by iintro H; iunfold RHf at H; icases H with ⟨H, -⟩; iexact H) γd γc γt γa 0 (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK iprop(£ 1 ∗ tokW) DS tokD hWKp hDSp
      (hW L' etcdCQ V' hL' (fun _ _ h => h.2)) (hD L' etcdCQ V' hL' (fun _ _ h => h.2) (fun _ _ h => h.1))
      $$ Hmi H0 HWK HDS Ht HtW1 HtD Hl2 Hcr Hrest Hid Hos
  · imod Htl2
    iexfalso; iapply token_exclusive $$ Htl Htl2

/-- **(1) first** (I-F, I-R): the start's share gives the first generation (`first`): its disk at `.fresh` (no WAL, the
empty data directory, `ifFirst`, at the empty committed log) and its protocol state. -/
theorem imgR_first_names {lm : lease.Mode} (h : FreshSpecs R c d bl i lm)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) :
    MemberDiskI.firstNames.law (ImgR.I R) c d bl i lm Addr := by
  intro L m σ hL hm hS
  iintro Hsh Hfs Hgs
  imod h.first Addr L m σ hL hm hS $$ Hsh Hfs with ⟨#Hcf, Hn, Hdf, Hw, Hd, #HC, Hp⟩
  imodintro
  iframe Hn
  iunfold memberPcRD
  iunfold memberPcR
  iunfold memberGenR
  iframe Hdf Hgs Hcf
  iexists (default : GName), MemberDur.fresh
  simp only [ImgR.I]
  isplitl [Hw Hd]
  · iunfold diskI
    iexists .none, DA.fresh, []
    iframe HC Hw Hd
    have hD := diskFresh_of_armU R.K R.RecRel h.relFresh h.ifFirst
    isplitl []
    · ipureintro; exact hD.1
    · ileft; ipureintro; exact hD.2
  · iexact Hp

theorem imgR_first {lm : lease.Mode} (h : FreshSpecs R c d bl i lm)
    (Addr : IProp etcdDistGF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) : MemberDiskI.first.law (ImgR.I R) c d bl i lm Addr := by
  intro L m σ hL hm hS
  iintro Hsh Hfs Hgs
  imod imgR_first_names R c d bl i h Addr L m σ hL hm hS $$ Hsh Hfs Hgs with ⟨-, Hpc⟩
  imodintro; iexact Hpc

end laws

/-! ## The handovers (law (4)'s steps; their K3 specs) -/

section handover
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable (R : ImgR GF)

/-- (K3, Task 1 + C9/C10; I-W, I-R, I-S; design §3 "the live representation is allocated at the one-way handover",
at `EtcdServer.Start` since 2026-12-11) **The WAL's handover at `Start`** (`server.go:531`, before `go s.run()`,
`:601`, starts the raft loop that `Save`s, `raft.go:182`, `:269-276`; the WAL was created in `bootstrapNewWAL`,
`bootstrap.go:892-894`, and has had no `Save`): the created WAL's handle, the code's half of its abstract state (from `Create`'s commit,
`memberU_createUpd`) and the store's pre-handover part give the WAL's live keep (`walLiveInv` with `walAbsU γw 1`: the
store's own half leaves its unborn invariant, which keeps the mark) with its crash law at the member's data
directory's certificates `SD L γd` (I-S, C10's ruling (B); until then it also took the records' receipts, which the
crash law no longer gives back), and the code's live handle.
`walOpen`'s statement at a first start: the same keep and crash law, the same code handle. (Ruling (C), WAL lead 6,
2026-12-13; I-W, I-R) No longer the code's half of the abstract state, nor the state `w` it was at (with its premises
`αw w ≠ none`, `WOk C (αw w) A`): `StartNode`'s lend gave both halves to raft's durability, allocated handed
(`rnFreshAllocK_holds`), so the keep is built from raft's lender, not from the code's half. (WAL lead 11, 2026-12-13;
ledger "The fresh handover reads the keep from raft's lender") It takes raft's mark `RH` (out of the member invariant's
`RHf`, `fresh_handoverAt`) with the cell's one-shot token `γs`, the persistent refutation of the WAL's unlent evidence and
a credit, and returns the mark: the realization reads the keep's νk from raft's lender (arm `B`) and closes the mark at
its arm holding `γs`. It runs inside the member invariant and the cell, at their mask. (WAL lead 17, 2026-12-13;
ledger "W02's `hWh`: P1 fails …", A) It takes raft's lend's receipt at the floor `γf`, `Rc L γw γf` (a parameter the
realization chooses with its `codeR_lend.law`; the member's: the WAL store's records at `γf`), which ties the keep's
snapshot hook to `γf`. (WAL lead 19, 2026-12-13) It is stated at the deployment's Go context `lctx` (`L`'s), the one the
keep's crash law takes its next generations at (`ImgR.walCrash`), as `walOpen`'s. (WAL lead 19, 2026-12-13; ledger "W02's `hWh` realized at the member") It takes the member's
rows `R.rows L` (the keep's crash law reads them; `codeFresh` carries them) and the data store's boot pin at `γf` at an
unsynced WAL (`dataHandoverAt.spec`'s), which reads `WLb`'s boot arm. (WAL lead 26, 2026-12-13; ledger "W02's `hView`",
codex-1's ruling 7677097155) It releases the loop's half of the started node's WAL view (the lent store's kit held it
from raft's lend's give, for the pre-handover crash): at whichever deposit raft's lend's node rows `Rn` (a parameter the
realization chooses with its `codeR_lend.law`) name, so the code that started the node gets its own view. -/
abbrev ImgR.walHandover.spec [lctx : GoLocalContext] (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γw γd γf γs : GName) (h : Loc) (C : List R.K.P.Ent),
    L.goose_go_local_context = lctx →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ (R.FW L).walHandleHoU γw h -∗ R.PreW L γw -∗ R.K.Clb C -∗ R.PinT L γf -∗ Rc L γw γf -∗
      R.rows L -∗ (∃ w0 : Perennial.EtcdGrove.Robust.WalAbs, R.WB L γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (R.K.αw w0)⌝) -∗
      R.RH L γw γs -∗ token (GF := GF) γs -∗ □ (R.U L γw -∗ False) -∗ £ 1 ={(⊤ \ ↑memberUN) \ ↑freshCellN}=∗
      ∃ WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW⌝ ∗ WK ∗ tokW ∗
        R.CodeWF L γw γf h ∗ R.RH L γw γs ∗
        (∀ (νk : WalNamesK GF) (wh : WalH GF), □ Rn L γw γf νk wh -∗ rnWalViewKF νk rnViewK0 true)

/-- (K3, Task 2 + D9/D10; I-B, I-L, I-S) **The data store's handover at `Start`** (`server.go:531`; after
`NewServer`'s constructors' commits at the boot stage, ci 0, and before the first apply, `raft.go:252`, which runs only
in the goroutine `Start` starts): the opened boot-stage store's handle (`isDataStoreO`), the open backend and its pre-handover part give the run-time representation (`dataStoreR_crash.spec`, I-L's
payload in place of S2's boot-stage certificate) and the code's handle. It takes the backend's handover part
`backendHoU` (what G2's `serverRows` returns, the open token lent to `NewServer`'s core). `dataOpen`'s statement at a first start. -/
abbrev ImgR.dataHandover.spec : Prop :=
  ∀ (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Fs.Ino),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ (R.FD L).isDataStoreO γd -∗ (R.FD L).backendHoU γd bk Lk Ir cfg γB i0 -∗ R.PreD L γd ={E}=∗
      ∃ (γf : GName) (DS tokD : IProp GF), ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗
        DS ∗ tokD ∗ R.CodeDF L γd γf bk ∗ R.PinT L γf

/-- (K3, E9; I-R) **`StartNode`'s handover** (`bootstrap.go:670-694`, `newRaftNode` → raft `node.go:271` `StartNode`,
inside `NewServer`, before `Start`): raft's initial state and the node's crash token (`memberRaftU`) go into raft's
durable invariant (`rnDurInvK` with its fresh flag), leaving raft's mark `RH`, raft's pre-handover part `PreR` (its
crash, with the stores', back to the initial state, `FreshSpecs.crashRS`, until `Start`) and the started node for the code
(`CodeR L .fresh`). **Realization constraint** (G2's finding, 2026-12-11): `newRaftNode` reads raft's state at
`StartNode` and allocates its crash-aware durability only later (`bootstrap.go:677-681` at the fork pin `ffcd2bf6`); a crash in between must not
lose `raftState … init`. So a realization's `CodeR L .fresh` is lend-shaped (`rnFreshLendK`, `InvNodeStart.lean:306`,
`newRaftNode`'s `RNLend` parameter): its read returns the state and its allocation moves it into `rnDurInvK`, with the
lender's `Qr`/`Qa` in an invariant reachable from `RH L ∗ PreR L`; this ghost step is then that lend's handing out.
(c'', 2026-12-11) It also takes the WAL's unlent evidence `U L γw`, which travels with raft's initial state until here
(the history is lent only now, `bootstrap.go:677-681`): the lender keeps it until the lend's give.
(2026-12-11, ledger "`ImgR.raftStart.spec` (skeleton E9)", coordinator-approved) It takes the member's rows
`R.rows L` (persistent configuration facts), which raft's mark `RH` carries to the crash (`protoCrash` must give the
next generation's `ProtoP`, which holds them; `skel/RaftProto.lean`'s `RH := rows`). -/
abbrev ImgR.raftStart.spec : Prop :=
  ∀ (L : GooseLocalGS GF) (E : CoPset) (γw γs : GName),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.rows L -∗ memberRaftU R.cl R.id ∗ R.U L γw ={E}=∗ R.RH L γw γs ∗ R.PreR L γs ∗ R.CodeR L γw .fresh

/-- **`StartNode`'s handover in a fresh-booted member** (E9; I-R; `bootstrap.go:677` inside `NewServer`, before
`Start`): with the code's one-shot StartNode token `γs`, its handover token `γh` (which refutes the cell's live arm),
the receipt of `Create`'s index-0 record (which refutes arm `U`) and `notCrashed`, arm `R`'s raft part `memberRaftU`
goes to raft's durable invariant (`raftStart`); arm `R` keeps raft's mark with the cell's StartNode token `γp` (`RHf`),
and the cell's pre-handover arm keeps raft's pre-handover part `PreR` with `γs` in its place. -/
theorem fresh_startNode (hSt : ImgR.raftStart.spec R) [hTr : ∀ L γ, Timeless (R.PreR L γ)]
    (L : GooseLocalGS GF) (E : CoPset)
    (hE : (↑memberUN : CoPset) ⊆ E) (hE' : (↑freshCellN : CoPset) ⊆ E \ ↑memberUN)
    (γw γd γc γt γa γh γp γl γs : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa -∗
      freshCell R L γw γd γa γh γp γl γs -∗ token (GF := GF) γh -∗ token (GF := GF) γs -∗
      snapAvailR (GF := GF) γa 0 -∗ notCrashed (hC := L.goose_crashGS) -∗ £ 1 -∗ R.rows L ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ token (GF := GF) γh ∗ R.CodeR L γw .fresh := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro #Hmi #Hcell Hth Hts #H0 Hnc Hlc Hrows
  unfold memberInvU
  imod inv_acc hE $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (⟨%w, %d, %C, Hw, Hd, HC, Hf, Ha, -, Hr⟩ | ⟨%d, %A, %C, Hd, Ha, #Hrs, #HC, %hmk, Hwh, Htk, Hr⟩ |
    ⟨Hcr, -⟩)
  · iexfalso; iapply snapAvailR_empty $$ H0 Ha
  · iunfold freshCell at Hcell
    imod inv_acc hE' $$ Hcell with ⟨Hc, Hclose2⟩
    icases Hc with (⟨HPw, HPd, Hrp⟩ | Hlive | ⟨Hcr2, -⟩)
    rotate_left
    · ihave Hf : ▷ (False : IProp GF) $$ [Hlive Hth]
      · inext
        icases Hlive with ⟨%γf, %WK, %tokW, %DS, %tokD, -, -, -, -, -, -, Hth2⟩
        iapply token_exclusive $$ Hth Hth2
      imod Hf
      iexfalso; iexact Hf
    · imod Hcr2
      iexfalso; iapply notCrashed_crashed $$ Hnc Hcr2
    imod Hrp
    icases Hrp with (Htp | ⟨-, Hts2⟩)
    rotate_left
    · iexfalso; iapply token_exclusive $$ Hts Hts2
    icases Hr with (Hr | Hr)
    rotate_left
    · iunfold RHf at Hr
      icases Hr with ⟨-, Htp2⟩
      iexfalso; iapply token_exclusive $$ Htp Htp2
    imod hSt L ((E \ ↑memberUN) \ ↑freshCellN) γw γs $$ Hrows Hr with ⟨Hrh, HpR, HcR⟩
    imod Hclose2 $$ [HPw HPd HpR Hts] with -
    · inext; ileft; iframe HPw HPd; iright; iframe HpR Hts
    imod Hclose $$ [Hd Ha Hwh Htk Hrh Htp] with -
    · inext; iright; ileft; iexists d, A, C; iframe Hd Ha Hrs HC Hwh Htk
      isplitr
      · ipureintro; exact hmk
      iright; iunfold RHf; iframe Hrh Htp
    imodintro; iframe Hnc Hth HcR
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end handover

end Skel
end etcd_dist
end EtcdGrove
end Perennial
