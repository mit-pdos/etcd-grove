/-
Lean-first (no Rocq counterpart).

# The collector machine's vocabulary (#68 H2b, 2026-11-30)

What the collector's program (`Collect`, `Collector`) is specified with, over an abstract report protocol
`P` (`collector/Proto.lean`; its instance is the refinement's):

* **`collSvc P`**, the report service's spec (net/rpc's `MethodSpec` of the service "Collector"): its one
  method `Report`, whose deposit is a report `va` fitting its Go types (`wireReport`, sent as
  `encReport va`) whose event is registered (`P.sent`), with the answers it takes (`answers`): an
  acknowledgment `ackOk P va` (accepted: `taken`; not accepted: `taken` or `stale`), or an error;
* `collSS P W a`: address `a` serves the report service (and nothing else) in the rpc world `W`;
* **`collShare P W D`**: the collector machine's share of the start: the protocol's laws, the world's
  service at the collector's address, net/rpc's listening protocol there, and its claim on the draw
  (`drawClaim`, `DrawDefs.lean`: two credits and two receipts give the protocol's ghost at the start, `n`
  nodes with no report, the checker of `checkCfg D` at its start: `collector.New`'s premise);
* `collRcvLaws_of`: a collector's `*Collector` meets the receiver's obligations for `collSvc P`
  (`CollRcvLaws`, `CodecColl.lean`), from `Collector.Report`'s spec (its refusal is the deposit's
  error answer: `newErr_errMsg`); `collSvc_errOk`: the service takes net/rpc's server errors
  (`Server.Accept`'s `srvServes`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecColl
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecInj
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.DrawDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Facts
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.Collector__Report
public import Net.Proof.net.rpc.Errs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove.HraftCheck EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (answers)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The collector's acknowledgment of report `va`**: an `Ack` whose `Accepted` says whether the
collector took it now (`taken`), or else that it took it before or the report is of an older
generation (`taken` or `stale`). -/
def ackOk (P : ReportProto GF) (va : ReportV) (rep : List w8) : IProp GF :=
  iprop(∃ acc : Bool, ⌜rep = encAck ⟨acc⟩⌝ ∗
    if acc then P.taken (uint.nat va.node) va.gen va.seq
    else P.taken (uint.nat va.node) va.gen va.seq ∨ P.stale (uint.nat va.node) va.gen)

/-- **The report service's spec** (the service "Collector"): its method `Report`, on a report `va`
fitting its Go types (its event's weight within a `uint64`, `Collector.Report`'s premise) whose event
is registered (`P.sent`), answered with an acknowledgment (`ackOk`) or an error. -/
def collSvc (P : ReportProto GF) : net.rpc.MethodSpec GF := fun M args Φ =>
  iprop(⌜M = go!"Report"⌝ ∗ ∃ va : ReportV,
    ⌜args = encReport va ∧ wireReport va ∧ va.ev.weight < 2 ^ 64⌝ ∗
    P.sent (uint.nat va.node) va.gen va.seq va.ev ∗ answers (ackOk P va) Φ)

/-- Address `a` serves the report service of `P`, and no other, in the rpc world `W`. -/
def collSS (P : ReportProto GF) (W : net.rpc.RpcWorld GF) (a : GoString) : Prop :=
  ∀ svc : GoString, W.SS a svc = if svc = go!"Collector" then some (collSvc P) else none

/-- **The collector machine's share of the start** (deployment `D`, rpc world `W`, report protocol
`P`): `P`'s laws, the report service at the collector's address, net/rpc's listening protocol there,
and its claim on the draw (helper sv: the start has no receipt, so the ghost comes from the draw, which
needs two, `DrawDefs.lean`): two credits and two receipts give `P`'s ghost at the start (`collector.New`'s:
every server with no report, the checker of the deployment's configuration at its start). -/
def collShare (P : ReportProto GF) (W : net.rpc.RpcWorld GF)
    (D : hraft_ant.Deployment) : IProp GF :=
  iprop(⌜P.Laws ∧ collSS P W D.collector⌝ ∗
    net.rpc.rpcLisP (Gg := hG.goose_globalGS) W D.collector [] [] ∗
    drawClaim (P.G (List.replicate D.kit.ns (W64 0, W64 0)) { state := init0 (hraft_ant.checkCfg D) }))

/-- The report service takes net/rpc's server errors (`Server.Accept`'s `srvServes`). -/
theorem collSvc_errOk (P : ReportProto GF) : ⊢ net.rpc.errOk (collSvc P) := by
  unfold net.rpc.errOk
  iintro !> %m %args %Φ %msg %Hmsg HS
  have hne := net.rpc.srvErrMsg_ne msg Hmsg
  unfold collSvc
  icases HS with ⟨-, %va, -, -, HA⟩
  unfold answers
  icases HA with ⟨-, H⟩
  imodintro
  iapply H
  ipureintro; exact hne

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]
variable [net.rpc.Assumptions] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- An `errors.New(msg)` error is an error with message `msg` (`net.rpc.errMsg`). -/
theorem newErr_errMsg (err : GoInterface) (msg : GoString) :
    newErr (GF := GF) err msg ⊢ net.rpc.errMsg err msg := by
  unfold newErr net.rpc.errMsg
  iintro ⟨%x, %he, #H⟩
  subst he
  iexists ⟨go.GoType.PointerType errors.errorString.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact net.rpc.errorString_ptr_isError
  imodintro
  iintro %Φ HΦ
  iapply H
  iexact HΦ

/-- What the collector's receiver knows (persistent): the collector package's initialization, `s` a
collector of `P`, `P`'s laws. -/
def collP (P : ReportProto GF) (s : Loc) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗
    isCollector P s ∗ ⌜P.Laws⌝)

instance collP_persistent (P : ReportProto GF) (s : Loc) : Persistent (collP (GF := GF) P s) := by
  unfold collP; infer_instance

set_option goose.wp.extras true

/-- `Report` meets the receiver's method obligation for `collSvc P` (`Collector.Report`'s spec). -/
theorem collMeth_Report (wp_Report : collector.Collector.Report.spec (GF := GF))
    (P : ReportProto GF) (s : Loc) :
    collMeth.spec (collP P s) s go!"Report" reportOwn encReport wireReport ackOwn encAck
      (collSvc P go!"Report") := by
  intro ap rp wa va Φ
  iintro %Ψ ⟨#HP, %Hl, HS, Hp, Hown, Hr⟩ HΨ
  iunfold collP at HP
  icases HP with ⟨#Hpk, #Hcol, %Hlaws⟩
  unfold collSvc
  icases HS with ⟨-, %v, %Hv, #Hsent, Hans⟩
  obtain ⟨hbs, hwv, hw64⟩ := Hv
  obtain rfl := encReport_inj va v Hl.2 hwv (by omega) hbs
  unfold reportOwn
  icases Hown with ⟨%Hrel, Hev⟩
  obtain ⟨hn, hg, hs⟩ := Hrel
  iapply fupd_wp
  imod eventOwn_persist $$ Hev with ⟨%Hevrel, #Hlog, #Hreq⟩
  imodintro
  wp_apply (wp_Report P s ap wa va.ev rp (zero_val tracer.Ack)) $$ [Hp Hr] as %e ⟨%a', Hr, Hpost⟩
  · iframe Hp Hr
    iframe #
    rw [hn, hg, hs]
    iframe Hsent
    ipureintro; exact ⟨Hevrel, Hlaws, hw64⟩
  iapply HΨ
  unfold answers
  icases Hans with ⟨Hok, Herr⟩
  icases Hpost with (#He | ⟨⟨%He, %Ha⟩, #Ht⟩ | ⟨⟨%He, %Ha⟩, Hts⟩)
  · iright
    iexists refusedMsg
    isplitr
    · ipureintro; unfold refusedMsg; simp
    isplitr
    · iapply newErr_errMsg $$ He
    iapply Herr
    ipureintro; unfold refusedMsg; simp
  · ileft
    isplitr
    · ipureintro; exact He
    iexists a', ⟨true⟩
    iframe Hr
    isplitr
    · unfold ackOwn ackRel; ipureintro; exact Ha
    iapply Hok
    unfold ackOk
    iexists true
    isplitr
    · ipureintro; rfl
    rw [← hn, ← hg, ← hs]
    simp only [↓reduceIte]
    iexact Ht
  · ileft
    isplitr
    · ipureintro; exact He
    iexists a', ⟨false⟩
    iframe Hr
    isplitr
    · unfold ackOwn ackRel; ipureintro; exact Ha
    iapply Hok
    unfold ackOk
    iexists false
    isplitr
    · ipureintro; rfl
    rw [← hn, ← hg, ← hs]
    simp only [↓reduceIte, Bool.false_eq_true]
    iexact Hts

/-- **A collector of `P` meets the receiver's obligations for the report service `collSvc P`**. -/
theorem collRcvLaws_of (wp_Report : collector.Collector.Report.spec (GF := GF))
    (P : ReportProto GF) (s : Loc) : CollRcvLaws (collP P s) s (collSvc P) where
  enc_Report := by
    intro args Φ
    unfold collSvc
    iintro ⟨-, %v, %Hv, -, -⟩
    ipureintro
    exact ⟨v, Hv.2.1, Hv.1⟩
  meth_Report := collMeth_Report wp_Report P s

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
