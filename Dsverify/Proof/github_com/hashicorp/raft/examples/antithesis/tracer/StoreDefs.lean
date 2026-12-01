/-
Lean-first (no Rocq counterpart).

# The tracer's store wrappers, as the specs see them (#68 H2b, helper ty, 2026-11-30)

The vocabulary of the specs of `tracer/stores.go`'s `tracedStable` and `tracedLogs` (hook R9's store side,
`iface/StoresH.lean`): raft is given the wrappers as stores whose writes' commits take the store's evidence
that the write is announced (`Ar op`) and give back the client's evidence that it was made (`Cl op`); the
wrappers sit over the kit's stores (`isStableStore`, `isLogStore`: no tokens).

* `isTStable s tc x own Ws Wb Ar Cl` / `isTLogs s tc x own Wl Ar Cl` (persistent): a wrapper of the store `x`
  (whose contents raft sees as `own`, its writes lending raft's windows `Ws`/`Wl`), reporting through the
  tracer of `tc`, with the caller's laws;
* **the caller's write laws** (helper tw's `emitStep` style; the hypotheses the protocol's `Proto/` lemmas
  supply: `ant_register_sync`/`ant_claim` for the report, `ant_arm` after it, `ant_disarm` at the end):
  `stWriteLaw tc Ws Ar Cl`, `logWriteLaw tc Wl Ar Cl`: with raft's window for the write `op` in hand, the
  write's report (`Begin`), which gives back the window, the armed token `Ar op`, and the step that turns
  the made token `Cl op` back into the report state (`End`); `logDelLaw tc Wl Ar Cl` (helper ls) the same for
  a `DeleteRange`, its report `delEvV` carrying the store's `FirstIndex()` and, when the delete reaches the
  store's `LastIndex()` with raft attached, raft's commit index (`FCommit`, with its provenance).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs
public import Dsverify.Proof.github_com.hashicorp.raft.iface.StoresH

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore)
open github_com.hashicorp.raft.proto (RLog)

/-- The event a stable store write is reported as (`evStableSetU(string(key), v)`,
`evStableSetS(string(key), Name(string(val)))`). -/
def stEvV : StableOp → Event
  | .setU kb v => evStableSetUV kb v
  | .set kb vb => evStableSetSV kb (nameV vb)

section delev
variable [GooseExts]

/-- The event a log store delete is reported as: `evLogDelete(min, max, first)`, and, when it reached the end
of the log with raft attached, the node's commit index `c` (`ev.Has |= FCommit; ev.Commit = int(c)`). -/
def delEvV (mn mx first : w64) : Option w64 → Event
  | none => evLogDeleteV mn mx first
  | some c => { evLogDeleteV mn mx first with has := (evLogDeleteV mn mx first).has ||| fCommit, commit := sint.Z c }

/-- The `Has` bit `FCommit` (`1 << 22`), on a Go `uint32`. -/
theorem has_or_commit (a : w32) : uint.nat (a ||| W32 4194304) = uint.nat a ||| fCommit := by
  show (a ||| 4194304#32).toNat = a.toNat ||| 4194304
  rw [BitVec.toNat_or]; rfl

end delev

section delrel
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- The event as `DeleteRange` sets it: the `FCommit` bit and the commit index. -/
theorem eventRel_commit (g : G.Event) (ev : Event) (c : w64) (h : eventRel g ev) :
    eventRel { g with Has' := g.Has' ||| W32 4194304, Commit' := c }
      { ev with has := ev.has ||| fCommit, commit := sint.Z c } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    -, h23, h24⟩ := h
  exact ⟨by show uint.nat (g.Has' ||| W32 4194304) = ev.has ||| fCommit; rw [has_or_commit, h0],
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, rfl, h23, h24⟩

end delrel

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- **A stable store write's report** (the caller's step): with raft's window for `op`, (helper ha, design (b)) first the
reply's flush (`beforeWrite`'s `flushReply`, `flushArg tc P'`: a writer deposits its window's second quarter there and
gets `P'`, the receipt, back), then
wrapper's role sync (`beforeWrite`'s `syncArgPre`, made unless `pre`, `NewRaft`'s own writes; the caller's `P` after it:
e.g. the window with the role reported pinned to it), then the report of `op` (`stEvV`), which gives back the
window (helper ev: as raft takes it back, `Wb`), the armed token, and the step from the made token back to the report
state. (helper sl) A write not waiting for `Attach` (`pre`) is `CurrentTerm` set to the tracer's `bootTerm` `b0`
(`SetUint64`'s condition). -/
def stWriteLaw (tc : TracerCtx GF) (b0 : w64) (Ws Wb Ar Cl : StableOp → IProp GF) : IProp GF :=
  iprop(□ ∀ (op : StableOp) (pre : Bool), ⌜pre = true → op = .setU (go!"CurrentTerm" : List w8) b0⌝ -∗
    Ws op -∗ ∃ P' : IProp GF, flushArg tc P' ∗
    (P' -∗ syncArgPre tc pre iprop(∀ r : Nat, emitStep tc.sc (stEvV op) r
      (fun r' => iprop(Wb op ∗ Ar op ∗ (Cl op ={⊤}=∗ tc.sc.R r'))))))

instance stWriteLaw_persistent (tc : TracerCtx GF) (b0 : w64) (Ws Wb Ar Cl : StableOp → IProp GF) :
    Persistent (stWriteLaw (GF := GF) tc b0 Ws Wb Ar Cl) := by
  unfold stWriteLaw; infer_instance

/-- **A log store append's report** (the caller's step): with raft's window for a non-empty `StoreLogs` of
`es` at `first..`, the report `log.store` (`evLogStore(first, entriesOf(logs))`), as `stWriteLaw` (its sync
always made: every append waits for `Attach`). -/
def logWriteLaw (tc : TracerCtx GF) (Wl Wi Ar Cl : LogOp → IProp GF) : IProp GF :=
  iprop(□ ∀ (first : Nat) (es : RLog), ⌜es ≠ []⌝ -∗ Wl (.store first es) -∗ ∃ P' : IProp GF,
    flushArg tc P' ∗ (P' -∗ syncArgPre tc false iprop(∀ r : Nat,
    emitStep tc.sc (evLogStoreV (W64 (first : Int)) (entsOf es)) r
      (fun r' => iprop(Wi (.store first es) ∗ Ar (.store first es) ∗ (Cl (.store first es) ={⊤}=∗ tc.sc.R r'))))))

instance logWriteLaw_persistent (tc : TracerCtx GF) (Wl Wi Ar Cl : LogOp → IProp GF) :
    Persistent (logWriteLaw (GF := GF) tc Wl Wi Ar Cl) := by
  unfold logWriteLaw; infer_instance

/-- **A log store delete's report** (the caller's step): with raft's window for a `DeleteRange(mn, mx)`, the
report `log.delete` (`delEvV`) of the store's `FirstIndex()` read `first` and, with `FCommit`, of a commit
index `c` raft's `CommitIndex()` returned (its provenance), as `stWriteLaw` (its sync first, made unless the
write is `NewRaft`'s own, `pre`). -/
def logDelLaw (tc : TracerCtx GF) (Wl Wi Ar Cl : LogOp → IProp GF) : IProp GF :=
  iprop(□ ∀ (main pre : Bool) (mn mx : w64), Wl (.del main (uint.nat mn) (uint.nat mx)) -∗ ∃ P' : IProp GF,
    flushArg tc P' ∗ (P' -∗ syncArgPre tc pre iprop(∀ (first : w64) (c : Option w64) (r : Nat),
    (∀ c0 : w64, ⌜c = some c0⌝ -∗ github_com.hashicorp.raft.cidxProv tc.γ tc.rc tc.i (uint.nat c0)) -∗
    emitStep tc.sc (delEvV mn mx first c) r
      (fun r' => iprop(Wi (.del main (uint.nat mn) (uint.nat mx)) ∗ Ar (.del main (uint.nat mn) (uint.nat mx)) ∗
        (Cl (.del main (uint.nat mn) (uint.nat mx)) ={⊤}=∗ tc.sc.R r'))))))

instance logDelLaw_persistent (tc : TracerCtx GF) (Wl Wi Ar Cl : LogOp → IProp GF) :
    Persistent (logDelLaw (GF := GF) tc Wl Wi Ar Cl) := by
  unfold logDelLaw; infer_instance

/-- (helper fw, fv's (A)) **A write's commit law**: the wrapper hands the inner store the window `Wi op` the
report's law gave back (the deployment's receipt), and holds the law's armed token `Aw op`; at the inner store's
commit (the opening of its atomic update, mask `⊤ ∖ storeN`) it swaps them for raft's window `Wl op` and raft's
armed token `Ar op`, and once raft's update has committed, raft's made token `Cl op` for the law's `Cw op`. -/
def commitLaw {α : Type} (Wi Wl Aw Ar Cl Cw : α → IProp GF) : IProp GF :=
  iprop(□ ∀ op : α, Wi op ∗ Aw op ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗
    Wl op ∗ Ar op ∗ (Cl op ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cw op))

instance commitLaw_persistent {α : Type} (Wi Wl Aw Ar Cl Cw : α → IProp GF) :
    Persistent (commitLaw (GF := GF) Wi Wl Aw Ar Cl Cw) := by
  unfold commitLaw; infer_instance

/-- The commit law that swaps nothing (the inner store lent raft's own window). -/
theorem commitLaw_id {α : Type} (W A C : α → IProp GF) : ⊢ commitLaw (GF := GF) W W A A C C := by
  iunfold commitLaw
  iintro !> %op ⟨HW, HA⟩
  imodintro
  iframe HW HA
  iintro HC
  imodintro
  iexact HC

/-- **A `*tracedStable`** over the store `x` (`isStableStore`), reporting through the tracer of `tc` (its
`bootTerm` read-only, as `Boot` left it), with the caller's laws. -/
def isTStable (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF)
    (Ws Wb Ar Cl : StableOp → IProp GF) : IProp GF :=
  iprop(∃ (t : Loc) (γa : ChanNames) (b0 : w64),
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable, go!"inner"] ↦□ GoInterface.ok x ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable, go!"t"] ↦□ t ∗
    isTracer t tc γa ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"bootTerm"] ↦□ b0 ∗ syncLaw tc ∗
    ∃ Wi Aw Cw : StableOp → IProp GF, isStableStore x own Wi ∗ stWriteLaw tc b0 Ws Wi Aw Cw ∗
      commitLaw Wi Wb Aw Ar Cl Cw)

instance isTStable_persistent s tc x own Ws Wb Ar Cl : Persistent (isTStable (GF := GF) s tc x own Ws Wb Ar Cl) := by
  unfold isTStable; infer_instance

/-- **A `*tracedLogs`** over the store `x` (`isLogStore`), reporting through the tracer of `tc`, with the
caller's laws. -/
def isTLogs (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : LogAbs → IProp GF)
    (Wl Ar Cl : LogOp → IProp GF) : IProp GF :=
  iprop(∃ (t : Loc) (γa : ChanNames),
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs, go!"inner"] ↦□ GoInterface.ok x ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs, go!"t"] ↦□ t ∗
    isTracer t tc γa ∗ syncLaw tc ∗ ∃ Wi Aw Cw : LogOp → IProp GF, isLogStore x own Wi ∗
      logWriteLaw tc Wl Wi Aw Cw ∗ logDelLaw tc Wl Wi Aw Cw ∗ commitLaw Wi Wl Aw Ar Cl Cw)

instance isTLogs_persistent s tc x own Wl Ar Cl : Persistent (isTLogs (GF := GF) s tc x own Wl Ar Cl) := by
  unfold isTLogs; infer_instance

/-- An atomic update of the stores' shape is monotone in what it commits to. -/
theorem ncau_mono {α : Type} (own K P P' : α → IProp GF) :
    (∀ A, P A -∗ P' A) ⊢ (|NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (K A ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ P A)) -∗
      |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (K A ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ P' A) := by
  iintro Hw HAU
  iapply ncfupd_wand
  isplitl [HAU]; · iexact HAU
  iintro H
  inext
  icases H with ⟨%A, Ho, Hc⟩
  iexists A
  iframe Ho
  iintro Ho'
  imod Hc $$ Ho' with HP
  imodintro
  iapply Hw $$ %A HP

/-- **A write's atomic update with the tokens, run with the armed token in hand**: the store's plain
atomic update, committing to the made token and the caller's continuation. -/
theorem ncau_arm {α : Type} (own : α → IProp GF) (f : α → α) (Ar Cl Ψ : IProp GF) :
    Ar ⊢ (|NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (own (f A) ∗ Ar ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ)) -∗
      |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (own (f A) ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ) := by
  iintro HAr HAU
  iapply ncfupd_wand
  isplitl [HAU]; · iexact HAU
  iintro H
  inext
  icases H with ⟨%A, Ho, Hc⟩
  iexists A
  iframe Ho
  iintro Ho'
  iapply Hc $$ [Ho' HAr]
  iframe

/-- **A delete's atomic update with the tokens, run with the armed token in hand** (`ncau_arm` for
`DeleteRange`, whose commit picks the new `LastIndex`). -/
theorem ncau_arm_del (own : LogAbs → IProp GF) (mn mx : Nat) (Ar Cl Ψ : IProp GF) :
    Ar ⊢ (|NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (∀ hi' : w64, own (A.delete mn mx hi') ∗ Ar ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ)) -∗
      |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (∀ hi' : w64, own (A.delete mn mx hi') ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ) := by
  iintro HAr HAU
  iapply ncfupd_wand
  isplitl [HAU]; · iexact HAU
  iintro H
  inext
  icases H with ⟨%A, Ho, Hc⟩
  iexists A
  iframe Ho
  iintro %hi' Ho'
  iapply Hc $$ %hi' [Ho' HAr]
  iframe

/-- (helper fw) **A write's atomic update through the commit law**: from the inner store's window `Wi` and the
law's armed token `Aw`, raft's update (lent raft's window `Wl`, committing with raft's armed token `Ar` to raft's
made token `Cl`) becomes the inner store's update committing to the law's made token `Cw`. -/
theorem ncau_commit {α : Type} (own : α → IProp GF) (f : α → α) (Wi Wl Aw Ar Cl Cw Ψ : IProp GF) :
    (Wi ∗ Aw ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Wl ∗ Ar ∗
        (Cl ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cw)) ⊢ Wi -∗ Aw -∗
      (Wl -∗ |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (own (f A) ∗ Ar ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ)) -∗
      |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (own (f A) ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cw ∗ Ψ) := by
  iintro Hc HWi HAw HK
  iapply ncfupd_fupd_l
  imod Hc $$ [HWi HAw] with ⟨HWl, HAr, HCl⟩
  · iframe HWi HAw
  imodintro
  iapply ncfupd_wand
  isplitl [HK HWl]; · iapply HK $$ HWl
  iintro H
  inext
  icases H with ⟨%A, Ho, Hk⟩
  iexists A
  iframe Ho
  iintro Ho'
  imod Hk $$ [Ho' HAr] with ⟨HCl', HΨ⟩
  · iframe Ho' HAr
  imod HCl $$ HCl' with HCw
  imodintro
  iframe HCw HΨ

/-- `ncau_commit` for `DeleteRange`, whose commit picks the new `LastIndex`. -/
theorem ncau_commit_del (own : LogAbs → IProp GF) (mn mx : Nat) (Wi Wl Aw Ar Cl Cw Ψ : IProp GF) :
    (Wi ∗ Aw ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Wl ∗ Ar ∗
        (Cl ={⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cw)) ⊢ Wi -∗ Aw -∗
      (Wl -∗ |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (∀ hi' : w64, own (A.delete mn mx hi') ∗ Ar ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cl ∗ Ψ)) -∗
      |NC={⊤ \ ↑github_com.hashicorp.raft.storeN,∅}=> ▷ ∃ A, own A ∗
        (∀ hi' : w64, own (A.delete mn mx hi') ={∅,⊤ \ ↑github_com.hashicorp.raft.storeN}=∗ Cw ∗ Ψ) := by
  iintro Hc HWi HAw HK
  iapply ncfupd_fupd_l
  imod Hc $$ [HWi HAw] with ⟨HWl, HAr, HCl⟩
  · iframe HWi HAw
  imodintro
  iapply ncfupd_wand
  isplitl [HK HWl]; · iapply HK $$ HWl
  iintro H
  inext
  icases H with ⟨%A, Ho, Hk⟩
  iexists A
  iframe Ho
  iintro %hi' Ho'
  imod Hk $$ %hi' [Ho' HAr] with ⟨HCl', HΨ⟩
  · iframe Ho' HAr
  imod HCl $$ HCl' with HCw
  imodintro
  iframe HCw HΨ

end defs

end HraftTrace
end EtcdGrove
end Perennial
