/-
**The server's raft contracts discharged from raft's node specs** (2026-10-16, stage R7b of the
raft v3.7 retarget, task B3; `notes/decisions.md`, D10). The three contracts the server's proofs
take on `raft.Node` and its storage -- `isRaftNodeIfc` (`Ready`, `Advance`, `Tick`, `Stop`,
`ReadIndex`), `raftPropose` (`Propose`) and `isRNMemStor` (`MemoryStorage.Append`),
`InvRaftNode.lean`/`InvRequest.lean` -- are theorems over raft's verified specs
(`Spec/go_etcd_io/raft/v3/node__*.lean`, `MemstorageInstance.lean`'s `memStorage_Append`), taken
as hypotheses the way a proof file takes its callees' specs; `Results.lean` instantiates them with
raft's linked `wp_*`. Lean-first (no Rocq counterpart).

What stays a premise (a persistent predicate below, so that it is visibly the only
assumption): `rnStopOk`, `Stop` returns. Raft's model never stops (`node.Stop` has no spec;
`run`'s stop case is vacuous: D10, "One premise stays").

The errors are proved to be ones the gRPC layer takes (`applyErrIs`): `nil` (`applyErrIs_nil`);
raft's `ErrStopped` (a package variable holding an `errors.New` error: the read package's facts,
`readInit`'s `errVarLeaf go_etcd_io.raft.v3.ErrStopped`); the context's (`applyErrIs_of_ctxErr`;
stage R7c, 2026-10-16: raft's `ctxErr` carries the value, `Canceled` or `DeadlineExceeded`, from
this repository's trust-boundary spec `context.ErrDone`, which `node.stepWithWaitOption` takes as
a callee; until then the premise `rnCtxErrOk`), by the read package's facts again (`errVarLeaf
context.Canceled`, `ctxDeadlineLeaf`), as `LinearizableReadNotify`'s own `ctx.Err()` is; and the
proposal's own result (`applyErrIs_of_stepErr`; stage R7c: raft's `propErr` carries `raft.Step`'s
error for the proposal, `stepErr`, `nil` or `ErrProposalDropped`, through the result channel's
handoff `propP`; until then the premise `rnPropErrOk` over any non-`nil` error), by the server's
package facts (`srvErrVars`' `errVarLeaf go_etcd_io.raft.v3.ErrProposalDropped`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Append
public import Spec.go_etcd_io.raft.v3.MemoryStorage__CreateSnapshot
public import Spec.go_etcd_io.raft.v3.MemoryStorage__SetHardState
public import Spec.go_etcd_io.raft.v3.MemoryStorage__InitialState
public import Spec.go_etcd_io.raft.v3.MemoryStorage__ApplySnapshot
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Compact
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! (2026-10-30, the repair) The premises `rnStopOk`/`rnStopOkStarted` (`Stop` returns) are gone:
raft's `node.Stop.spec` covers `Stop`, over the node's whole running token. -/

/-! ## Raft's node, by the wrapper's names -/

/-- Raft's node, by the wrapper's names (the node API's `isNode` of the node `nl` in the
server's cluster). -/
def rnIsNode (γ : RNNames GF) : IProp GF :=
  letI := srvStor (GF := GF) γ.node
  isNode γ.nl γ.node.cl srvClusterN γ.id

instance rnIsNode_persistent (γ : RNNames GF) : Persistent (rnIsNode (GF := GF) γ) := by
  unfold rnIsNode
  letI := srvStor (GF := GF) γ.node
  exact isNode_persistent _ _ _ _

/-- The `MemoryStorage`'s registration, by the wrapper's names (`isRaftNode`'s `Hreg`). -/
abbrev rnMemStorReg (γ : RNNames GF) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  memStorReg γ.ms γ.γs

/-- The `raft.Node` interface value holding the `*node` `γ.nl`. -/
abbrev rnNodeIface (γ : RNNames GF) : GoInterface :=
  interface.mkOk (go.GoType.PointerType node.ty) #γ.nl.loc

/-- **The node's inbound methods** (persistent; D21 M2, 2026-10-19): `Step` of a peer's message
(the node API's `stepIn`, over a context the node API takes) and the two reports, which
`EtcdServer.Process`/`ReportUnreachable`/`ReportSnapshot` call (from the transport's goroutines,
as soon as it starts: so stated apart from `isRaftNodeIfc`, whose `ReadIndex` needs the server's
committed index, allocated later). -/
def rnStepIfc (γ : RNNames GF) (n : GoInterface) : IProp GF :=
  letI := srvStor (GF := GF) γ.node
  iprop(∃ ni : GoInterfaceOk, ⌜n = GoInterface.ok ni⌝ ∗
    □ (∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ml : Loc),
      {{ nodeCtx ctx cd ∗ stepIn γ.node.cl srvClusterN γ.id ml }}
        (App (App (Val #(methods ni.ty go!"Step" ni.v)) (Val #(GoInterface.ok ctx))) (Val #ml))
      {{ (err : GoInterface), RET #err; nodeErr cd err }}) ∗
    □ (∀ x : w64, {{ True }} (App (Val #(methods ni.ty go!"ReportUnreachable" ni.v)) (Val #x))
      {{ RET #(); True }}) ∗
    □ (∀ (x : w64) (st : SnapshotStatus), {{ True }}
      (App (App (Val #(methods ni.ty go!"ReportSnapshot" ni.v)) (Val #x)) (Val #st))
      {{ RET #(); True }}))

instance rnStepIfc_persistent (γ : RNNames GF) (n : GoInterface) :
    Persistent (rnStepIfc (GF := GF) γ n) := by
  unfold rnStepIfc; infer_instance


/-! ## The errors -/

/-- **A done context's error is one the gRPC layer can take**: raft's `ctxErr` carries the value
(`ctxErrVal`: `context.Canceled` or `context.DeadlineExceeded`, by `context.ErrDone`), which the
read package's facts make `applyErrIs` (`errVarLeaf context.Canceled`, `ctxDeadlineLeaf`), as
`LinearizableReadNotify`'s own `ctx.Err()` is. -/
theorem applyErrIs_of_ctxErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      ctxErr cd err -∗ applyErrIs err := by
  iintro #Hpkg #Hcerr
  ihave #Hprd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hprd
  icases Hinit with ⟨-, -, -, -, -, -, -, #HCan, #HDE⟩
  iunfold ctxErr at Hcerr
  icases Hcerr with ⟨-, -, -, #Hval⟩
  iunfold ctxErrVal at Hval
  icases Hval with ⟨%Hty, #Hcv⟩
  cases err with
  | nil => exact absurd Hty (by simp [context.isTypedErr])
  | ok ce =>
    icases Hcv with (#Hcv | #Hcv)
    · iapply errVar_applyErrIs _ (GoInterface.ok ce) $$ HCan
      iexists ce
      iframe Hcv
      ipureintro; rfl
    · icases HDE with ⟨%eD, #HeD, %HDl, #HDm⟩
      icombine Hcv HeD gives %Hce
      cases Hce
      obtain ⟨hl, hIs, hty, hkey, hG, hF⟩ := HDl
      -- (errors-is-deadline) `DeadlineExceeded`'s value is `deadlineExceededError{}`
      ihave #PctxD : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
      · iPkgInit
      ihave %HdeD := deadlineExceeded_deTypedErr _ $$ PctxD HeD
      -- (reflect-ext) `DeadlineExceeded`'s value is `deadlineExceededError{}`: `errReflOk`
      ihave %HvD := deadlineExceeded_value _ $$ PctxD HeD
      iapply applyErrIs_valLeaf _ hl hIs hty hkey hG hF HdeD
        (by cases HvD; exact go_etcd_io.etcd.cache.v3.errReflOk_deadline _) $$ HDm

/-- **The error of a `node` call that hands a message to `run`** (`nodeErr`: `nil`, `ErrStopped`,
or the context's), as the gRPC layer takes it (`applyErrIs`). -/
theorem applyErrIs_of_nodeErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      nodeErr cd err -∗ applyErrIs err := by
  iintro #Hpkg #Herr
  iunfold nodeErr at Herr
  icases Herr with (%Hnil | #Hstop | #Hcerr)
  · subst Hnil
    iapply applyErrIs_nil
  · ihave #Hprd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hprd
    icases Hinit with ⟨-, -, -, -, -, -, #HES, -, -⟩
    ihave ⟨%e, #He, #Ha⟩ := errVarLeaf_get _ $$ HES
    iunfold errStopped at Hstop
    icases Hstop with ⟨#He', %Hne⟩
    icombine He He' gives %Heq
    subst Heq
    iexact Ha
  · iapply applyErrIs_of_ctxErr cd err $$ Hpkg Hcerr

/-- **The error of raft's `ReadIndex`, identified** (`nodeReadErrIs`; k8s etcd3 7c-2 part 2, S3b):
`nil`, raft's `ErrStopped`, or a done context's error (`context.isCtxErr`, from `context`'s
initializer). -/
theorem nodeReadErrIs_of_nodeErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      nodeErr cd err -∗ nodeReadErrIs err := by
  iintro #Hpkg #Herr
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold nodeErr at Herr
  iunfold nodeReadErrIs
  icases Herr with (%Hnil | #Hstop | #Hcerr)
  · ileft; ipureintro; exact Hnil
  · iunfold errStopped at Hstop
    icases Hstop with ⟨#He, -⟩
    iright; ileft; iexact He
  · iunfold ctxErr at Hcerr
    icases Hcerr with ⟨-, -, -, #Hval⟩
    iunfold ctxErrVal at Hval
    icases Hval with ⟨-, (#Hc | #Hd)⟩
    · iright; iright; iapply context.isCtxErr_of_Canceled $$ Pctx Hc
    · iright; iright; iapply context.isCtxErr_of_DeadlineExceeded $$ Pctx Hd

/-- **A proposal's own result is one the gRPC layer can take**: raft's `stepErr` (`nil` or
`ErrProposalDropped`), by the server's package facts (`srvErrVars`' `errVarLeaf` of raft's
`ErrProposalDropped`). -/
theorem applyErrIs_of_stepErr (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      stepErr err -∗ applyErrIs err := by
  iintro #Hpkg #Herr
  iunfold stepErr at Herr
  icases Herr with (%Hnil | #Hpd)
  · subst Hnil
    iapply applyErrIs_nil
  · ihave Hinit : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hinit with ⟨-, ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, #HPD, -⟩⟩, -⟩
    iunfold errProposalDropped at Hpd
    icases Hpd with ⟨#He, %Hne⟩
    cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      iapply errVar_applyErrIs _ (GoInterface.ok e) $$ HPD
      iexists e
      iframe He
      ipureintro; rfl

/-- **The error of a proposal** (`propErr`: `nodeErr`, or the proposal's own result), as the
gRPC layer takes it. -/
theorem applyErrIs_of_propErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      propErr cd err -∗ applyErrIs err := by
  iintro #Hpkg #Herr
  iunfold propErr at Herr
  icases Herr with (#Hn | #Hs)
  · iapply applyErrIs_of_nodeErr cd err $$ Hpkg Hn
  · iapply applyErrIs_of_stepErr err $$ Hpkg Hs

/-- **The error of a proposal, identified** (#84 (ii) S1, 2026-12-05): `propErr`'s cases, as
`raftPropErrIs` names them (`nodeReadErrIs_of_nodeErr`'s, and `ErrProposalDropped`). -/
theorem raftPropErrIs_of_propErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      propErr cd err -∗ raftPropErrIs err := by
  iintro #Hpkg #Herr
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold raftPropErrIs
  iunfold propErr at Herr
  icases Herr with (#Hn | #Hs)
  · iunfold nodeErr at Hn
    icases Hn with (%Hnil | #Hstop | #Hcerr)
    · ileft; ipureintro; exact Hnil
    · iunfold errStopped at Hstop
      icases Hstop with ⟨#He, -⟩
      iright; ileft; iexact He
    · iunfold ctxErr at Hcerr
      icases Hcerr with ⟨-, -, -, #Hval⟩
      iunfold ctxErrVal at Hval
      icases Hval with ⟨-, (#Hc | #Hd)⟩
      · iright; iright; iright; iapply context.isCtxErr_of_Canceled $$ Pctx Hc
      · iright; iright; iright; iapply context.isCtxErr_of_DeadlineExceeded $$ Pctx Hd
  · iunfold stepErr at Hs
    icases Hs with (%Hnil | #Hpd)
    · ileft; ipureintro; exact Hnil
    · iunfold errProposalDropped at Hpd
      icases Hpd with ⟨#He, -⟩
      iright; iright; ileft; iexact He

/-! ## The entries -/

/-- The server's `entriesAt` as raft's list of read-only entries (the converse of
`entriesAt_of_entRO`). -/
theorem entRO_of_entriesAt (ls : List Loc) (es : List EntryModel) :
    entriesAt (GF := GF) ls es ⊢ [∗list] l;e ∈ ls;es.map EntryModel.toM, entRO l e := by
  iintro H
  iunfold entriesAt at H
  icases H with ⟨%Hlen, #Hall⟩
  iapply BigSepL2.bigSepL2_intro
  isplit
  · ipureintro; simp [Hlen]
  iintro !> %k %l %m %Hl %Hm
  rw [List.getElem?_map] at Hm
  cases He : es[k]? with
  | none => rw [He] at Hm; cases Hm
  | some e =>
    rw [He] at Hm
    simp only [Option.map_some, Option.some.injEq] at Hm
    subst Hm
    ihave #H := Hall $$ %k %l %e %Hl %He
    iunfold entryAt at H
    iexact H

/-- `rnFits` is `MemoryStorage.Append`'s premise, of the converted batch. -/
theorem rnFits_toM (es : List EntryModel) (h : rnFits es) :
    ∀ e0, (es.map EntryModel.toM).head? = some e0 →
      uint.Z e0.Index' + ((es.map EntryModel.toM).length : Int) ≤ 2 ^ 61 := by
  intro e0 he0
  rw [List.head?_map] at he0
  cases hh : es.head? with
  | none => rw [hh] at he0; cases he0
  | some e =>
    rw [hh] at he0
    simp only [Option.map_some, Option.some.injEq] at he0
    subst he0
    have := h e hh
    simpa [EntryModel.toM] using this

/-! ## The discharges -/

/-- **The error of `Propose`** (the node API's: `nil`, `ErrStopped`, `ErrProposalDropped` or the
context's), as the gRPC layer takes it. -/
theorem applyErrIs_of_proposeErr (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      (⌜err = interface.nil⌝ ∨ errStopped err ∨ errProposalDropped err ∨ ctxErr cd err) -∗
      applyErrIs err := by
  iintro #Hpkg #Herr
  icases Herr with (%Hnil | #Hs | #Hpd | #Hc)
  · iapply applyErrIs_of_nodeErr cd err $$ Hpkg []
    iunfold nodeErr; ileft; ipureintro; exact Hnil
  · iapply applyErrIs_of_nodeErr cd err $$ Hpkg []
    iunfold nodeErr; iright; ileft; iexact Hs
  · iapply applyErrIs_of_stepErr err $$ Hpkg []
    iunfold stepErr; iright; iexact Hpd
  · iapply applyErrIs_of_ctxErr cd err $$ Hpkg Hc

/-- The cluster's kind reads only the cluster. -/
theorem srvClusterOk_congr (γ1 γ2 : ServerRaftNames) (h : γ1.raft = γ2.raft) :
    srvClusterOk (GF := GF) γ1 = srvClusterOk γ2 := by
  unfold srvClusterOk; rw [h]

variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The node meets `raftPropose`** (2026-10-27: the node API's `node.Propose.spec`, the server's
proposal registered and its update converted, `srvProp_register`/`srvPropAu_api`; and
`node.ApplyConfChange.spec` in a static cluster for a change `ccRaftOk` admits,
`ccShrink_addVoter`): the proposals' witnesses are the server's registry's
(`srvPropWits_of`). -/
theorem raftPropose_of_isNode (E : RNEnv GF) (γ : RNNames GF)
    (wp_Propose : letI := srvStor (GF := GF) γ.node;
      node.Propose.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      rnEnvOk E γ ∗ rnIsNode γ ∗ srvRaftLogInv E.γr.raft ⊢
      raftPropose E.γr.raft (rnNodeIface γ) := by
  letI := srvStor (GF := GF) γ.node
  iintro ⟨#Hpkg, #Henv, #Hnode, #Hinv⟩
  iunfold rnIsNode at Hnode
  ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  iunfold rnEnvOk at Henv
  icases Henv with ⟨-, %Hn, -, -, -, -, -, -⟩
  obtain ⟨Hraft, -, -⟩ := Hn
  ihave #Hnode' : isNode γ.nl E.γr.raft.raft.cl srvClusterN γ.id $$ []
  · rw [Hraft]; iexact Hnode
  ihave %Hdup : ⌜E.γr.raft.raft.cl.dup = false⌝ $$ []
  · ihave #Hcl := Hinv
    iunfold srvRaftLogInv at Hcl
    icases Hcl with ⟨-, #Hcl, -⟩
    iunfold srvClusterOk at Hcl
    icases Hcl with ⟨-, -, -, -, %H, -⟩
    ipureintro; exact H
  ihave %Hmd : ⌜E.γr.raft.raft.cl.maxData = some (2 ^ 30)⌝ $$ []
  · ihave #Hcl := Hinv
    iunfold srvRaftLogInv at Hcl
    icases Hcl with ⟨-, #Hcl, -⟩
    iunfold srvClusterOk at Hcl
    icases Hcl with ⟨-, -, -, -, -, -, -, -, -, -, %H⟩
    ipureintro; exact H.2.1
  iunfold raftPropose
  iexists ⟨go.GoType.PointerType node.ty, #γ.nl.loc⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hinv
  isplitr
  · iapply srvPropWits_of E.γr.raft $$ Hinv
  iintro !> %ctx %cd %dsl %data %Q %Φ !> ⟨#Hctx, #Hdata, %Hne, %Hlen, Harg, Hlc⟩ HΦ
  ihave #Hnctx := txnCtx_nodeCtx ctx cd $$ Hctx
  iunfold srvPropArg at Harg
  icases Harg with ⟨Hfr, Hau, #HQinv⟩
  -- (2026-10-27) the proposal registered with the server's registry, then proposed once with the
  -- node API's update
  imod srvProp_register E.γr.raft data Q ⊤ (fun _ _ => CoPset.mem_full) $$ Hinv Hfr
    with ⟨%γQ, %γt, #Hel, #HQ, Htk⟩
  ihave Hapi := srvPropAu_api E.γr.raft data Q γQ γt Hne $$ Hinv Hel HQ Htk Hlc Hau
  wp_apply wp_Propose γ.nl E.γr.raft.raft.cl srvClusterN γ.id dsl data ctx cd $$ [Hapi]
    as %err #Herr
  · iframe #
    -- (raft-entsize §3) the cluster's bound on proposed data (`2^30`), above the server's `2^27`
    isplitr
    · ipureintro; intro b h; rw [Hmd] at h; cases h; omega
    rw [Hdup]
    iexact Hapi
  iapply HΦ
  isplitr
  · iunfold srvPropRes
    isplitr
    · iunfold srvDeposited
      iexists (γQ, γt)
      iexact Hel
    iunfold srvIsProp
    iexists γQ, γt
    iframe Hel HQ HQinv
  · ihave #Herr' := propErrS_propErr _ _ _ cd err $$ Herr
    isplitr
    · iapply applyErrIs_of_propErr cd err $$ Hpkg Herr'
    iapply raftPropErrIs_of_propErr cd err $$ Hpkg Herr'

/-- **The node meets `raftApplyCC`** (D43 M3; 2026-10-27: over the node API; 2026-10-30, the
repair: `node.ApplyConfChange.spec`, the decision the cluster's rule's by `confPolicy_decide`
(`srvClusterOk`'s policy, the committed log delivered, `deliveredLogLb_committed`); the membership
at `k` the view's (2026-11-24, raft's option D: `node.ApplyConfChange.spec` takes `confAt` at `k`,
until then the conf entries between the view and `k` skipped, `skippedIn_noConf`): both the
voters' (`srv_confAt_simple` at `k`; 2026-12-04, apply-viewrow: the view's membership by
`raftApplyCC`'s row, until then `confAt_agree` with `nodeConfig_confAt`; the row after by
`confAt_decided` and `srv_confAt_simple` at `k + 1`); the stopped answer refuted by the running token's share,
`nodeRunning_stopped`; until then `node.ApplyConfChange.dynamicSpec` at the decoder): with the
driver's view and the committed log delivered; its answer is the view at `⟨k + 1, m'⟩`. (I-N, member-start lead 14,
2026-12-12) Two cases of the view, no row premise: not boot-pending, the cluster's configuration
(`nodeConfig_confAt_notPend`), the voters'; boot-pending (a restart inside the bootstrap batch), raft's law
`node.ApplyConfChange.boot_pending` from the server's facts `srvCCBoot`, the voters raft's (`srv_bootVoters`). -/
theorem raftApplyCC_of_isNode (γr : ServerRaftNames) (γ : RNNames GF) (Hraft : γr.raft = γ.node)
    (wp_ApplyConfChange : letI := srvStor (GF := GF) γ.node;
      node.ApplyConfChange.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ rnIsNode γ ∗ srvClusterOk γ.srv ∗
      srvRaftLogInv γr ⊢
      raftApplyCC γ.srv γ.nl (rnNodeIface γ) := by
  letI := srvStor (GF := GF) γ.node
  iintro ⟨#Hpraft, #Hnode, #Hcl, #Hinv⟩
  iunfold rnIsNode at Hnode
  ihave %Huntr := srvClusterOk_untraced γ.srv $$ Hcl
  iunfold srvClusterOk at Hcl
  iunfold raftApplyCC
  iexists ⟨go.GoType.PointerType node.ty, #γ.nl.loc⟩
  isplitr
  · ipureintro; rfl
  iintro !> %c %cm %l %v %k %e %m' %q %Hpre %Hboot %Φ !> ⟨Hc, Hcfg, #Hdl, Hrun⟩ HΦ
  obtain ⟨h1, h2, h3, o', h5, h6, h7, -⟩ := Hpre
  obtain ⟨hrule, hcov, hnext⟩ := Hboot
  have hk1 : k < l.length := (List.getElem?_eq_some_iff.1 h2).1
  have hk : k ≤ l.length := Nat.le_of_lt hk1
  ihave #Hcom := deliveredLogLb_committed γ.nl γ.node.cl srvClusterN l $$ Hdl
  -- the voters' membership at every index of the committed log delivered (D3)
  have Hsimp : ∀ j, j ≤ l.length →
      srvRaftLogInv (GF := GF) γr ∗ isCommittedLogLb γ.node.cl l ⊢
        |={⊤}=> confAt γ.node.cl j (Membership.simple γ.node.cfg) := by
    intro j hj
    rw [← Hraft]
    exact srv_confAt_simple γr l j hj ⊤ (by simp) (by simp)
  imod (Hsimp k hk) $$ [Hinv Hcom] with #Hsk
  · iframe Hinv Hcom
  imod (Hsimp (k + 1) hk1) $$ [Hinv Hcom] with #Hsk1
  · iframe Hinv Hcom
  by_cases hbp : bootPend γ.node.cl v.applied v.membership
  · -- (I-N; member-start lead 14) **a boot-pending view** (a restart inside the bootstrap batch): raft's law
    -- `node.ApplyConfChange.boot_pending`, from the server's facts `srvCCBoot`: the view covers the first `k`
    -- bootstrap voters, so it is at `k`, and the change is the `k`-th voter's `AddNode`, decided by the rule
    have Hcc : srvRaftLogInv (GF := GF) γr ∗ isCommittedLogLb γ.node.cl l ⊢
        |={⊤}=> ⌜∀ e ∈ l, e.type = W32 1 → ccWideOk γ.node.cfg e.data⌝ := by
      rw [← Hraft]
      exact srv_committed_ccBoot γr l ⊤ (by simp)
    imod Hcc $$ [Hinv Hcom] with %Hall
    · iframe Hinv Hcom
    imod srv_bootVoters γr ⊤ (by simp) $$ Hinv with %Hbv
    ihave #Hinv2 := Hinv
    iunfold srvRaftLogInv at Hinv2
    icases Hinv2 with ⟨-, -, -, -, -, -, %Hvs⟩
    icases Hcl with ⟨#Hisc, #Hpol, -, -, -, -, %Hkeep, -⟩
    obtain ⟨Hbv, Hnd⟩ := Hbv
    rw [Hraft] at Hbv Hnd Hvs
    have hnd : γ.node.cl.bootVoters.Nodup := by rw [Hbv]; exact Hnd
    have hc : ∀ x ∈ γ.node.cl.bootVoters.take k, x ∈ v.membership.voters := by rw [Hbv]; exact hcov
    have hka : v.applied = k := Nat.le_antisymm h1 (hbp.covered_le hnd hc)
    have hkb : k < γ.node.cl.bootLen := hka ▸ hbp.1
    obtain ⟨x, hx⟩ : ∃ x, γ.node.vs[k]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hbv, γ.node.cl.bootVoters_length]; exact hkb)⟩
    obtain ⟨ht, hid⟩ := hnext x hx
    have hv : γ.node.cl.bootVoters[k]? = some cm.nodeId := by rw [Hbv, hx, hid]
    have hs : GMap.size (bootPfx γ.node.cl (k + 1)).voters < 2 ^ 62 := by
      show GMap.size (GMap.listToSet (γ.node.cl.bootVoters.take (k + 1))) < 2 ^ 62
      rw [GMap.size_list_to_set _ (hnd.sublist (List.take_sublist _ _))]
      have hl : (γ.node.cl.bootVoters.take (k + 1)).length ≤ γ.node.vs.length := by
        rw [Hbv, List.length_take]; omega
      have := Hvs.2.2.2
      omega
    -- the membership after: the next prefix (`bootPend.add_voter`)
    have hbpk : bootPend γ.node.cl k v.membership := hka ▸ hbp
    obtain ⟨-, hm⟩ := hbpk.add_voter cm ht hv hs
    have hm' : m' = bootPfx γ.node.cl (k + 1) := Option.some.inj (h7.symm.trans hm)
    subst hm'
    -- the rule's decision at `k`, at the cluster's membership there (the voters', `srvRuleKeeps`)
    have hr := hrule (Membership.simple γ.node.cfg)
    have hstep : (ConfDecision.ofRule (γ.node.rule (List.take k l) (Membership.simple γ.node.cfg) e)).step
        (Membership.simple γ.node.cfg) = some (Membership.simple γ.node.cfg) := by
      by_cases ht1 : e.type = W32 1
      · rw [hr]
        exact (Hkeep (l.take k) e).1 ht1 (Hall e (List.mem_of_getElem? h2) ht1) _ hr
      · exact absurd ((Hkeep (l.take k) e).2 ht1) (by rw [hr]; simp)
    imod confPolicy_decide γ.node.cl srvClusterN srvConfN ⊤ γ.node.rule l k e
        (Membership.simple γ.node.cfg) _ h2 h3 (fun _ _ => CoPset.mem_full) hstep
        $$ [Hisc Hpol Hcom Hsk] with #Hdec
    · iframe Hisc Hpol Hcom Hsk
    ihave #Hdec' : confDecided γ.node.cl k (ConfDecision.apply (.v1 cm)) $$ []
    · rw [show ConfDecision.apply (.v1 cm) = ConfDecision.ofRule (γ.node.rule (List.take k l)
        (Membership.simple γ.node.cfg) e) by rw [hr]; rfl]
      iexact Hdec
    -- the last bootstrap entry reaches the voters' membership (`srv_confAt_simple` at `k + 1`)
    ihave #Hlast : iprop(⌜k + 1 < γ.node.cl.bootLen⌝ ∨
        confAt γ.node.cl (k + 1) (bootPfx γ.node.cl (k + 1))) $$ []
    · by_cases hlt : k + 1 < γ.node.cl.bootLen
      · ileft; ipureintro; exact hlt
      · iright
        have hfull : bootPfx γ.node.cl (k + 1) = Membership.simple γ.node.cfg := by
          unfold bootPfx
          rw [List.take_of_length_le (by rw [γ.node.cl.bootVoters_length]; omega), Hbv]
          rfl
        rw [hfull]
        iexact Hsk1
    wp_apply (node.ApplyConfChange.boot_pending wp_ApplyConfChange γ.nl γ.node.cl srvClusterN γ.id c cm l k e v
        h1 hbp hnd hc h2 h3 ht hv hs Huntr) $$ [Hc Hcfg] as %csp %cs Hres
    · iframe #
      iframe Hc Hcfg
    icases Hres with (⟨Hcs, Hcfg, %Hcsi⟩ | ⟨%-, #Hst⟩)
    · iapply HΦ
      iframe Hcfg Hrun
      iexists cs
      iframe Hcs
      ipureintro; exact Hcsi
    · iexfalso
      iapply nodeRunning_stopped γ.nl γ.node.cl srvClusterN q $$ [Hrun Hst]
      iframe Hrun Hst
  -- not boot-pending: the view is the cluster's configuration (`nodeConfig_confAt_notPend`), the voters'
  -- (`srv_confAt_simple`, `confAt_agree`); member-start lead 14: until then `raftApplyCC`'s row premise
  icases Hcl with ⟨#Hisc, #Hpol, -⟩
  ihave ⟨Hcfg, #Hca⟩ := nodeConfig_confAt_notPend γ.nl γ.node.cl srvClusterN v hbp $$ Hcfg
  imod (Hsimp v.applied (by omega)) $$ [Hinv Hcom] with #Hsa
  · iframe Hinv Hcom
  ihave %Hrow0 := confAt_agree γ.node.cl v.applied v.membership (Membership.simple γ.node.cfg) $$ [Hca Hsa]
  · iframe Hca Hsa
  ihave #Hck : confAt γ.node.cl k v.membership $$ []
  · rw [Hrow0]; iexact Hsk
  have hstep : (ConfDecision.ofRule (γ.node.rule (List.take k l) v.membership e)).step
      v.membership = some m' := by
    rw [h5]; exact h6
  imod confPolicy_decide γ.node.cl srvClusterN srvConfN ⊤ γ.node.rule l k e v.membership m'
      h2 h3 (fun _ _ => CoPset.mem_full) hstep $$ [Hisc Hpol Hcom Hck] with #Hdec
  · iframe Hisc Hpol Hcom Hck
  ihave #Hdec' : confDecided γ.node.cl k (ConfDecision.apply o') $$ []
  · rw [show ConfDecision.apply o' = ConfDecision.ofRule (γ.node.rule (List.take k l)
      v.membership e) by rw [h5]; rfl]
    iexact Hdec
  wp_apply (wp_ApplyConfChange γ.nl γ.node.cl srvClusterN γ.id c (.v1 cm) o' l k e v m'
      h1 (fun hb => absurd hb hbp) h2 h3 (fun h => absurd Huntr h)) $$ [Hc Hcfg] as %csp %cs Hres
  · iframe #
    iframe Hc Hcfg
    ileft
    ipureintro; exact ⟨by assumption, by assumption⟩
  icases Hres with (⟨Hcs, Hcfg, %Hcsi⟩ | ⟨%-, #Hst⟩)
  · iapply HΦ
    iframe Hcfg Hrun
    iexists cs
    iframe Hcs
    ipureintro; exact Hcsi
  · iexfalso
    iapply nodeRunning_stopped γ.nl γ.node.cl srvClusterN q $$ [Hrun Hst]
    iframe Hrun Hst

/-- **The node meets `isRaftNodeIfc`** (2026-10-27: over the node API; 2026-10-30, the repair:
raft's unified specs, `Stop` too, so no premise): `ApplyConfChange` (`raftApplyCC_of_isNode`),
`Ready` from `node.Ready.spec`, `Advance` from `node.Advance.spec` (at the driver's view after
the batch, its conf entries skipped from the view's index, `skippedIn_noConf`; the append receipt
`advReceipt`'s at the frozen prefix `[]`; the stopped answer refuted by the loop's half), `Tick`
from `node.Tick.spec`, `Stop` from `node.Stop.spec`, `ReadIndex` from `node.ReadIndex.spec`, the
context committed to the read's update after the committed log the caller's bound names
(`srvReadCtx_commit`, by the context's fresh token); the registration `E.RQ id n Qr` is the
context's (`srvRQ`), the error `applyErrIs_of_nodeErr`'s (through `nodeErrS_nodeErr`);
(#101 item 10, 2026-12-21) `TransferLeadership` from `node.TransferLeadership.spec`, at the server's
untraced cluster (`srvClusterOk_untraced`). -/
theorem isRaftNodeIfc_of_isNode (E : RNEnv GF) (γ : RNNames GF) (s : Loc) (issued : GName)
    (wp_Ready : letI := srvStor (GF := GF) γ.node; node.Ready.spec (GF := GF) (hG := hG))
    (wp_Advance : letI := srvStor (GF := GF) γ.node;
      node.Advance.spec (GF := GF) (hG := hG))
    (wp_Tick : letI := srvStor (GF := GF) γ.node; node.Tick.spec (GF := GF) (hG := hG))
    (wp_Stop : letI := srvStor (GF := GF) γ.node; node.Stop.spec (GF := GF) (hG := hG))
    (wp_ReadIndex : letI := srvStor (GF := GF) γ.node;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (wp_ApplyConfChange : letI := srvStor (GF := GF) γ.node;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    (hPend : srvMemIds_pend.law (GF := GF))
    (wp_TransferLeadership : letI := srvStor (GF := GF) γ.node;
      node.TransferLeadership.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      rnEnvOk E γ ∗ rnIsNode γ ∗ srvCommittedInv s E.γr ∗
      rnMemStorReg γ ∗ srvRdCtxInv E.γr.raft issued ⊢
      isRaftNodeIfc E γ (rnNodeIface γ) := by
  letI := srvStor (GF := GF) γ.node
  iintro ⟨#Hpkg, #Henv, #Hnode, #Hcinv, #Hreg, #Hci⟩
  ihave #Hnode0 := Hnode
  iunfold rnIsNode at Hnode0
  ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Henv' := Henv
  iunfold rnEnvOk at Henv'
  icases Henv' with ⟨⟨%HT, -⟩, %Hn, -, #Hinv, -, -, -, %HRQ⟩
  obtain ⟨Hraft, Hpre, Hai0⟩ := Hn
  ihave #Hcl : srvClusterOk γ.srv $$ []
  · iunfold srvRaftLogInv at Hinv
    icases Hinv with ⟨-, #H, -⟩
    rw [srvClusterOk_congr γ.srv E.γr.raft (by rw [Hraft])]
    iexact H
  ihave #Hisc : isCluster γ.node.cl srvClusterN $$ []
  · iunfold srvClusterOk at Hcl
    icases Hcl with ⟨#H, -⟩
    iexact H
  -- (raft-entsize §3) the cluster's bound on proposed data (`srvClusterOk`)
  ihave %Hmd : ⌜γ.node.cl.maxData = some (2 ^ 30)⌝ $$ []
  · iunfold srvClusterOk at Hcl
    icases Hcl with ⟨-, -, -, -, -, -, -, -, -, -, %H⟩
    ipureintro; exact H.2.1
  iunfold isRaftNodeIfc
  iexists ⟨go.GoType.PointerType node.ty, #γ.nl.loc⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply raftApplyCC_of_isNode E.γr.raft γ Hraft wp_ApplyConfChange
    iframe Hpraft Hnode Hcl Hinv
  isplitr
  · -- `Ready`
    iintro !> %Φ !> - HΦ
    wp_apply wp_Ready γ.node.cl srvClusterN γ.id γ.nl $$ [] as %ch #Hch
    · iframe #
    iapply HΦ
    iexact Hch
  isplitr
  · -- `Advance`, after a `Ready` without a snapshot
    iintro !> %d %ce %es %p %S %r %Φ !> ⟨Hbusy, Hcv, Hrcpt, Hrun, #Hrok, #Hlbd⟩ HΦ
    iunfold rnBusyN at Hbusy
    iunfold rnAdvReceipt at Hrcpt
    iunfold rnCfgAt at Hcv
    iunfold rnView at Hcv
    iunfold srvCfgView at Hcv
    icases Hcv with ⟨%v, Hcfg, %Hok⟩
    -- (R2d'a A6) the view is over the ghost log, of which the log handed out is a prefix
    have e : (([] : List EntryModel) ++ rnGhost γ (d ++ ce)).map EntryModel.toLE =
        srvLE γ.srv (d ++ ce) ++
          (γ.a0.drop (γ.pre ++ (d ++ ce)).length).map EntryModel.toLE := by
      simp [rnGhost, srvLE]
    have el : (([] : List EntryModel) ++ rnGhost γ (d ++ ce)).length =
        (srvLE γ.srv (d ++ ce) ++
          (γ.a0.drop (γ.pre ++ (d ++ ce)).length).map EntryModel.toLE).length := by
      rw [← e, List.length_map]
    have Hlen : (srvLE γ.srv (d ++ ce)).length ≤
        (([] : List EntryModel) ++ rnGhost γ (d ++ ce)).length := by
      rw [el, List.length_append]; omega
    -- (2026-11-24, option D) the view's membership at the committed log handed out, where
    -- `Advance` moves the view; (2026-12-04, apply-viewrow) the view's membership row
    -- (the view's own index beyond the log handed out: `Advance`'s `confAt` there is the view's,
    -- `nodeConfig_confAt`; raft-bootpend: `confView`, `nodeConfig_confView`)
    -- (I-N; member-start lead 16) the ghost log committed (`rnGhost_rlog`); at a boot-pending view the applied
    -- members' row puts the view at or past it (`srvMemIds_pend.law`), so past the log handed out
    ihave ⟨%G, #HG, %HGe⟩ := rnGhost_rlog γ E.γr.raft (d ++ ce) ⟨Hraft, Hpre, Hai0⟩ $$ [Hrok Hlbd]
    · iframe Hrok Hlbd
    have Hrow' : v.membership =
        Membership.simple (srvMemIds (W64 0) E.γr.raft.raft.boot γ.k0 (E.γr.raft.pre ++ G)) := by
      rw [HGe, Hraft]
      have h := Hok.2.2
      simp only [List.nil_append] at h
      exact h
    imod hPend E.γr.raft γ.k0 G v Hrow' $$ [Hinv HG] with %Hpl
    · iframe Hinv HG
    have Hgl : (rnGhost γ (d ++ ce)).length = (E.γr.raft.pre ++ G).length := by rw [HGe]
    have Hva : v.applied ≤ (srvLE E.γr.raft G).length := by
      have h := Hok.2.1
      simp only [List.nil_append] at h
      simp only [srvLE, List.length_map]
      omega
    have hle : bootPend γ.node.cl v.applied v.membership → (srvLE γ.srv (d ++ ce)).length ≤ v.applied := by
      intro hb
      have h1 := Hpl (by rw [Hraft]; exact hb)
      have h2 : (srvLE γ.srv (d ++ ce)).length ≤ (rnGhost γ (d ++ ce)).length := by
        simpa using Hlen
      omega
    ihave ⟨Hbusy, #Hdl⟩ := nodeDriver_deliveredLogLb _ _ _ _ $$ Hbusy
    ihave #Hcom := deliveredLogLb_committed γ.nl γ.node.cl srvClusterN _ $$ Hdl
    ihave #HGc : isCommittedLogLb γ.node.cl (srvLE E.γr.raft G) $$ []
    · iunfold srvRLogLb at HG
      icases HG with ⟨#H, -⟩
      rw [← Hraft]; iexact H
    have Hsimp : ∀ (l : List LogEntry) (j : Nat), j ≤ l.length →
        srvRaftLogInv (GF := GF) E.γr.raft ∗ isCommittedLogLb γ.node.cl l ⊢
          |={⊤}=> confAt γ.node.cl j (Membership.simple γ.node.cfg) := by
      intro l j hj
      rw [← Hraft]
      exact srv_confAt_simple E.γr.raft l j hj ⊤ (by simp) (by simp)
    imod (Hsimp _ _ Hva) $$ [Hinv HGc] with #Hsa
    · iframe Hinv HGc
    imod (Hsimp _ _ (Nat.le_refl _)) $$ [Hinv Hcom] with #Hsl
    · iframe Hinv Hcom
    -- the membership at the committed log handed out (`Advance`'s premise): a boot-pending view is past it;
    -- else the view is the cluster's configuration (`nodeConfig_confAt_notPend`), the voters'
    -- (`srv_confAt_simple` at the ghost log, `confAt_agree`), as at the log's end (D3)
    ihave ⟨Hcfg, #Hsk⟩ : nodeConfig γ.nl γ.node.cl srvClusterN v ∗
        □ (confAt γ.node.cl (max v.applied (srvLE γ.srv (d ++ ce)).length) v.membership ∨
          ⌜(srvLE γ.srv (d ++ ce)).length ≤ v.applied⌝) $$ [Hcfg]
    · by_cases hbp : bootPend γ.node.cl v.applied v.membership
      · iframe Hcfg
        imodintro; iright; ipureintro; exact hle hbp
      ihave ⟨Hcfg, #Hca⟩ := nodeConfig_confAt_notPend γ.nl γ.node.cl srvClusterN v hbp $$ Hcfg
      iframe Hcfg
      ihave %Hrow := confAt_agree γ.node.cl v.applied v.membership (Membership.simple γ.node.cfg) $$ [Hca Hsa]
      · iframe Hca Hsa
      imodintro; ileft
      rcases Nat.le_total v.applied (srvLE γ.srv (d ++ ce)).length with h | h
      · rw [Nat.max_eq_right h, Hrow]; iexact Hsl
      · rw [Nat.max_eq_left h]; iexact Hca
    wp_apply (wp_Advance γ.nl γ.node.cl srvClusterN γ.id
        ⟨memStorIface γ.ms, srvLE γ.srv (d ++ ce), p, some (es.map EntryModel.toM, none), γ.key, S, r⟩
        (es.map EntryModel.toM) none v rfl (fun _ h => by cases h) (fun _ => hle))
      $$ [Hbusy Hrcpt Hcfg] as Hres
    · iframe #
      iframe Hbusy Hrcpt Hcfg
      try iexact Hsk
    icases Hres with (⟨Hdrv, #Hal, Hcfg⟩ | ⟨#Hst, -⟩)
    · iapply HΦ
      iframe Hrun
      isplitl [Hdrv Hcfg]
      · iunfold rnDrv
        isplitl [Hdrv]
        · iExactEq Hdrv; rfl
        iunfold rnCfgAt
        iunfold rnView
        iunfold srvCfgView
        iexists ⟨max v.applied (srvLE γ.srv (d ++ ce)).length, v.membership⟩
        iframe Hcfg
        ipureintro
        -- (I-N) the new row: the log and the membership unchanged
        obtain ⟨Hbnd, ⟨Hn1, Hn2⟩⟩ := Hok
        refine ⟨Hbnd, ⟨Nat.max_le.2 ⟨Hn1, ?_⟩, Hn2⟩⟩
        simp only [List.nil_append] at Hlen ⊢; omega
      iapply nodeAppliedLb_mono γ.node.cl γ.key _ _ (by simp [srvLE]) $$ Hal
    · iexfalso
      iapply nodeRunning_stopped γ.nl γ.node.cl srvClusterN _ $$ [Hrun Hst]
      iframe Hrun Hst
  isplitr
  · -- `Advance` after a snapshot `Ready`: the view at the snapshot is the voters' (D3:
    -- `srv_confAt_simple` at the snapshot's committed log, `confAt_agree`)
    iintro !> %d %A' %es %p %l %S %r %Φ !> ⟨Hbusy, Hrc, #Hcert, Hrun⟩ HΦ
    iunfold rnBusyS at Hbusy
    icases Hbusy with ⟨Hdrv, Hcv, %Hsn⟩
    obtain ⟨hA', hd, hdl, hpos, h61, hwa, -, Hids⟩ := Hsn
    iunfold rnCfgAt at Hcv
    -- (R2d'a A6) at a restart, the snapshot at or above the backend's log (R2d'a's A8,
    -- derived since S1, `rnRestartOk_winAbove`, recorded at the receive: `rnBusyS`'s pure, R2d'a task 4)
    have Hab : γ.a0 = [] ∨ γ.a0.length ≤ uint.nat l.snap.Metadata'.Index' :=
      hwa.imp_right Nat.le_of_lt
    iunfold rnView at Hcv
    iunfold srvCfgView at Hcv
    icases Hcv with ⟨%v, Hcfg, %Hok⟩
    obtain ⟨Hbnd, -⟩ := Hok
    ihave #Hsv := snapshotCert_valid γ.node.cl srvClusterN l.snap hpos h61 $$ [Hisc Hcert]
    · iframe Hisc Hcert
    iunfold snapshotValid at Hsv
    icases Hsv with ⟨%ls, %ms, #Hls, #Hms, -, %Hsf⟩
    obtain ⟨hls, -, -, -, -⟩ := Hsf
    -- the snapshot's log and the log before, as long as the loan's delivered log
    have hlA : (γ.pre ++ A').length = uint.nat l.snap.Metadata'.Index' := by
      have h := congrArg List.length hA'
      simp only [srvLE, strip, List.length_map] at h
      rw [h, hdl]
    have hld : (γ.pre ++ d).length ≤ uint.nat l.snap.Metadata'.Index' := by
      have h := hd.length_le
      simp only [srvLE, strip, List.length_map] at h
      omega
    -- (R2d'a A6) the ghost log before within the snapshot, and at the snapshot the log handed out
    have hgd : (([] : List EntryModel) ++ rnGhost γ d).length ≤
        uint.nat l.snap.Metadata'.Index' := by
      simp only [rnGhost, List.nil_append, List.length_append, List.length_drop]
      simp only [List.length_append] at hld
      rcases Hab with h | h
      · rw [h]; simp only [List.length_nil]; omega
      · omega
    have hgA : rnGhost γ A' = γ.pre ++ A' := by
      unfold rnGhost
      rcases Hab with h | h
      · rw [h]; simp
      · rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    -- the voters' membership at every index of the snapshot's committed log (D3)
    have Hsimp : ∀ k, k ≤ ls.length →
        srvRaftLogInv (GF := GF) E.γr.raft ∗ isCommittedLogLb γ.node.cl ls ⊢
          |={⊤}=> confAt γ.node.cl k (Membership.simple γ.node.cfg) := by
      intro k hk
      rw [← Hraft]
      exact srv_confAt_simple E.γr.raft ls k hk ⊤ (by simp) (by simp)
    imod (Hsimp ls.length (Nat.le_refl _)) $$ [Hinv Hls] with #Hsl
    · iframe Hinv Hls
    ihave %Hms := confAt_agree γ.node.cl ls.length ms (Membership.simple γ.node.cfg) $$ [Hms Hsl]
    · iframe Hms Hsl
    -- (member-start lead 24a, 2026-12-13) the view may be boot-pending (a restart inside the bootstrap batch):
    -- `Advance`'s boot-pending premise is only for a `Ready` without a snapshot, which replaces the view
    wp_apply (wp_Advance γ.nl γ.node.cl srvClusterN γ.id
        ⟨memStorIface γ.ms, srvLE γ.srv A', p, some (es.map EntryModel.toM, some l), γ.key, S, r⟩
        (es.map EntryModel.toM) (some l) v rfl (fun l' h => by cases h; exact hdl)
        (fun hL _ => by cases hL))
      $$ [Hdrv Hrc Hcfg] as Hres
    · iframe #
      simp only [advReceipt]
      iframe Hdrv Hrc Hcfg
    icases Hres with (⟨Hdrv, #Hal, ⟨%m, Hcfg, #Hca, %Hcsm⟩⟩ | ⟨#Hst, -⟩)
    · ihave %Hm' := confAt_agree γ.node.cl ls.length m ms $$ [Hca Hms]
      · rw [hls]; iframe Hca Hms
      iapply HΦ
      iframe Hrun
      isplitl [Hdrv Hcfg]
      · iunfold rnDrv
        isplitl [Hdrv]
        · iExactEq Hdrv; rfl
        iunfold rnCfgAt
        iunfold rnView
        rw [hgA]
        iunfold srvCfgView
        iexists ⟨uint.nat l.snap.Metadata'.Index', m⟩
        iframe Hcfg
        ipureintro
        rw [List.nil_append]
        have hm : m = Membership.simple γ.node.cfg := Hm'.trans Hms
        subst hm
        have hlen' : uint.nat l.snap.Metadata'.Index' ≤ (γ.pre ++ A').length := by
          have := hlA; simp only [List.length_append] at this ⊢; omega
        -- (I-N) the new row: the applied members' ids at the snapshot are the voters (`rnBusyS`'s)
        exact ⟨Hbnd, hlen', congrArg Membership.simple Hids.symm⟩
      iapply nodeAppliedLb_mono γ.node.cl γ.key _ _ (by
        simp only [srvLE, List.length_map]; omega) $$ Hal
    · iexfalso
      iapply nodeRunning_stopped γ.nl γ.node.cl srvClusterN _ $$ [Hrun Hst]
      iframe Hrun Hst
  isplitr
  · -- `Tick`
    iintro !> %Φ !> - HΦ
    wp_apply wp_Tick γ.nl γ.node.cl srvClusterN γ.id $$ []
    · iframe #
    iapply HΦ
    itrivial
  isplitr
  · -- `Stop`
    iintro !> %Φ !> Hrun HΦ
    wp_apply wp_Stop γ.nl γ.node.cl srvClusterN γ.id $$ [Hrun] as ⟨#Hst, %x, Hvac, -⟩
    · iframe #; iframe Hrun
    iapply HΦ
    iframe Hst
    iexists x
    iexact Hvac
  isplitr
  rotate_left
  · isplitr
    · -- (#101 item 10) `TransferLeadership`, at the server's untraced cluster
      iintro !> %ctx %cd %lead %tr %Φ !> #Hctx HΦ
      ihave %Htr := srvClusterOk_untraced (γ := γ.srv) $$ Hcl
      wp_apply wp_TransferLeadership γ.nl γ.node.cl srvClusterN γ.id lead tr ctx cd Htr $$ []
      · iframe #
      iapply HΦ
      itrivial
    · iexact Hnode0
  · -- `ReadIndex`
    iintro !> %ctx %cd %sl %id %n %Qr %Φ !> ⟨#Hctx, #Hsl, #Hcal, #Hau, Hfresh⟩ HΦ
    imod committedAtLeast_log s E.γr n ⊤ CoPset.subseteq_top $$ Hcinv Hcal with ⟨%L, #HL, %HnL⟩
    ihave #HL0 : isCommittedLogLb E.γr.raft.raft.cl (srvLE E.γr.raft L) $$ []
    · iunfold srvRLogLb at HL; icases HL with ⟨#H, -⟩; iexact H
    imod srvReadCtx_commit E.γr.raft issued (beBytes id) Qr (srvLE E.γr.raft L) ⊤
        (fun _ _ => CoPset.mem_full) $$ Hinv Hci Hfresh Hau HL0 with ⟨#Hrc, #Haft⟩
    ihave #Hnctx : nodeCtx ctx cd $$ []
    · iunfold nodeCtx
      iright
      iexact Hctx
    ihave #Hrc' : isReadCtx γ.node.cl srvClusterN (beBytes id) (srvReadQ E.γr.raft Qr) $$ []
    · rw [← Hraft]; iexact Hrc
    ihave %Htr := srvClusterOk_untraced (γ := γ.srv) $$ Hcl
    wp_apply wp_ReadIndex γ.nl γ.node.cl srvClusterN γ.id sl (beBytes id)
      (srvReadQ E.γr.raft Qr) ctx cd Htr $$ [] as %err #Herr
    · iframe #
      -- (raft-entsize §3) the read context's 8 bytes, within the cluster's bound (`2^30`)
      ipureintro; intro b h; rw [Hmd] at h; cases h; rw [beBytes_length]; omega
    ihave #Herr' := nodeErrS_nodeErr _ _ _ cd err $$ Herr
    iapply HΦ
    isplitr
    · iapply applyErrIs_of_nodeErr cd err $$ Hpkg Herr'
    isplitr
    · iapply nodeReadErrIs_of_nodeErr cd err $$ Hpkg Herr'
    · iintro %_
      rw [HRQ]
      iunfold srvRQ
      iintro !>
      iexists srvLE E.γr.raft L
      iframe Hrc Haft
      ipureintro
      rw [srvLE_length, Hpre]
      omega

/-- **The node meets `rnStepIfc`** (D21 M2; 2026-10-27: the node API's `node.Step`,
`ReportUnreachable`, `ReportSnapshot`). -/
theorem rnStepIfc_of_isNode (γ : RNNames GF)
    (wp_Step : letI := srvStor (GF := GF) γ.node; node.Step.spec (GF := GF) (hG := hG))
    (wp_ReportUnreachable : letI := srvStor (GF := GF) γ.node;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (wp_ReportSnapshot : letI := srvStor (GF := GF) γ.node;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (2026-11-12, trace-check implementation step 1) an untraced cluster: `ReportSnapshot` is
    -- refused at a traced one
    (htr : Cluster.trace γ.node.cl = none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ rnIsNode γ ⊢
      rnStepIfc γ (rnNodeIface γ) := by
  letI := srvStor (GF := GF) γ.node
  iintro ⟨#Hpkg, #Hnode⟩
  iunfold rnIsNode at Hnode
  ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  iunfold rnStepIfc
  iexists ⟨go.GoType.PointerType node.ty, #γ.nl.loc⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %ctx %cd %ml %Φ !> ⟨#Hctx, Hst⟩ HΦ
    wp_apply wp_Step γ.nl γ.node.cl srvClusterN γ.id ml ctx cd $$ [Hst] as %err #Herr
    · iframe #; iframe Hst
    iapply HΦ
    iapply nodeErrS_nodeErr $$ Herr
  isplitr
  · iintro !> %x %Φ !> - HΦ
    wp_apply wp_ReportUnreachable γ.nl γ.node.cl srvClusterN γ.id x $$ []
    · iframe #
    iapply HΦ
    itrivial
  · iintro !> %x %st %Φ !> - HΦ
    wp_apply wp_ReportSnapshot γ.nl γ.node.cl srvClusterN γ.id x st htr $$ []
    · iframe #
    iapply HΦ
    itrivial

end bridge

end EtcdGrove
end Perennial
