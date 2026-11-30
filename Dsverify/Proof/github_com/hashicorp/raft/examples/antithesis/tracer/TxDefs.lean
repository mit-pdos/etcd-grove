/-
Lean-first (no Rocq counterpart).

# The tracer's wrappers, as the specs see them (#68 H2b, helper tx, 2026-11-30)

The vocabulary of the specs of `tracer/fsm.go`, `tracer/transport.go` and `Tracer`'s remaining methods
(`observe`, `Attach`, `Boot`, `flushReply`, `reportReply`):

* `isTFSM f t tc γa s`: a `*tracedFSM` over the kit's store `s`, reporting through the tracer `t`;
* **the caller's steps** (persistent laws, the hypotheses the wrappers' specs leave to the deployment,
  helper tw's `emitStep` style: the tracer only orders and delivers, the law does the report protocol's
  work):
  - `syncLaw tc`: a report point outside raft's main goroutine (an outgoing call, a delivery, an
    `Apply`) can borrow a quarter of raft's role ghost (`roleW`) and report that role. **Not
    dischargeable today**: raft lends `roleW` only to its main goroutine's windows and to observers
    (hook R6); the replication, election and FSM goroutines hold none;
  - `applyLaw tc fsmOwn`: the report of `fsm.apply` of a committed command, with the commit index raft
    returned (`cidxProv`);
  - the transport's send, return and fail laws (`TxLaws`, below).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TracerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.iface.FSM
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (RCtx isRaft roleW cidxProv)
open github_com.hashicorp.raft.gprot (GNames)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- **A `*tracedFSM`** over the kit's store `s`, reporting through the tracer `t`. -/
def isTFSM (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) : IProp GF :=
  iprop(f.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM, go!"inner"] ↦□ s ∗
    f.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM, go!"t"] ↦□ t ∗ isTracer t tc γa)

instance isTFSM_persistent (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) :
    Persistent (isTFSM (GF := GF) f t tc γa s) := by
  unfold isTFSM; infer_instance

/-- **A report point off raft's main goroutine** (the caller's step; not dischargeable today, see the
header): a quarter of raft's role ghost at some role `st`, borrowed until the report is made, and the
report of that role. -/
def syncLaw (tc : TracerCtx GF) : IProp GF :=
  iprop(□ ∀ _u : Unit, |={⊤}=> ∃ st : w32, roleW tc.rc st ∗ roleStep tc (roleNameV (uint.nat st)) iprop(True) ∗
    (roleW tc.rc st ={⊤}=∗ True))

instance syncLaw_persistent (tc : TracerCtx GF) : Persistent (syncLaw (GF := GF) tc) := by
  unfold syncLaw; infer_instance

/-- **The report of `fsm.apply`** (the caller's step): raft applies the committed command `e` at `k`, the
next after `k0` (`isFSM`'s `Apply` premises), the server's commit index read as `c` (with its
provenance); the report `evApply(k, entOf e, c)` keeps the FSM's state. -/
def applyLaw (tc : TracerCtx GF) (fsmOwn : Nat → IProp GF) : IProp GF :=
  iprop(□ ∀ (k0 k : Nat) (e : github_com.hashicorp.raft.proto.Entry) (c : w64) (r : Nat),
    fsmOwn k0 -∗ ⌜k0 < k ∧ e.kind = github_com.hashicorp.raft.proto.kCommand⌝ -∗
    github_com.hashicorp.raft.gprot.CIdx tc.γ k e -∗ github_com.hashicorp.raft.gprot.durLb tc.γ tc.i k -∗
    github_com.hashicorp.raft.noCmdBetween tc.γ k0 k -∗ cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗
    emitStep tc.sc (evApplyV (W64 k) (entOf e) c) r (fun r' => iprop(tc.sc.R r' ∗ fsmOwn k0)))

instance applyLaw_persistent (tc : TracerCtx GF) (fsmOwn : Nat → IProp GF) :
    Persistent (applyLaw (GF := GF) tc fsmOwn) := by
  unfold applyLaw; infer_instance

end defs

end HraftTrace
end EtcdGrove
end Perennial
