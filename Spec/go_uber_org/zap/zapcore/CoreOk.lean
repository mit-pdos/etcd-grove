/-
The contract of a zapcore `Core` (p2-su-zap, 2026-12-24; `notes/real-startup-plan.md`, piece C): what
zap's `Logger` needs of the core it logs through, met by `nopCore` (`zap.NewNop`), by `ioCore` (the core
of every logger `zap.Config.Build` builds) and by the sampler around it.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.fmt.ErrorOk
public import Perennial.Proof.fmt.Args

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`core.Write` needs nothing of the entry or the fields** (persistent): it returns nil or an error
`fmt` can print. True of `nopCore`, and of `ioCore` as far as its `Write` is modelled without encoding the
fields; a `Write` that encodes them needs its fields readable, and this is the place to say so. -/
def zapcore.coreWrites (core : GoInterface) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜core = GoInterface.ok ci⌝ ∗
    ∀ (ent : zap.zapcore.Entry) (fields : GoSlice),
      {{ True }}
        (App (App (Val #(methods ci.ty go!"Write" ci.v)) (Val #ent)) (Val #fields))
      {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err }})

instance zapcore.coreWrites_persistent (core : GoInterface) :
    Persistent (zapcore.coreWrites (GF := GF) core) := by
  unfold zapcore.coreWrites; infer_instance

/-- **`e` is where zap reports its own failures** (persistent; a logger's `ErrorOutput`): `Write` and
`Sync` need nothing of the caller and return. -/
def zapcore.errSinkOk (e : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
    □ fmt.writeSpec ei iprop(True) (fun _ _ _ => iprop(True)) ∗
    {{ True }} (App (Val #(methods ei.ty go!"Sync" ei.v)) (Val #()))
    {{ (err : GoInterface), RET #err; True }})

instance zapcore.errSinkOk_persistent (e : GoInterface) :
    Persistent (zapcore.errSinkOk (GF := GF) e) := by
  unfold zapcore.errSinkOk; infer_instance

theorem zapcore.errSink_Sync {ei : GoInterfaceOk} :
    zapcore.errSinkOk (GF := GF) (GoInterface.ok ei) ⊢
      {{ True }} (App (Val #(methods ei.ty go!"Sync" ei.v)) (Val #()))
      {{ (err : GoInterface), RET #err; True }} := by
  unfold zapcore.errSinkOk
  iintro ⟨%ei', %he, -, #H⟩
  injection he with he'
  subst he'
  iexact H

/-- **An entry a core agreed to log** (exclusive): not yet written, with no hooks and at most one core,
whose `Write` meets its contract. At most one: etcd's loggers have one core (no `zapcore.NewTee`), and two
errors would be combined by `multierr`. A write error is reported to its `ErrorOutput`, nil until
`Logger.check` sets it. -/
def zapcore.loggedEntry (ce : Loc) (msg : GoString) (after : GoInterface) : IProp GF :=
  iprop(∃ (v : zap.zapcore.CheckedEntry) (cs : List GoInterface), ce ↦ v ∗
    ⌜v.dirty' = false ∧ v.after' = after ∧ cs.length ≤ 1 ∧ v.Entry'.Message' = msg⌝ ∗
    (⌜v.ErrorOutput' = GoInterface.nil⌝ ∨ zapcore.errSinkOk v.ErrorOutput') ∗
    v.before' ↦* ([] : List GoFunc) ∗ v.cores' ↦* cs ∗
    ownSliceCap GoInterface v.cores' (DFrac.own 1) ∗
    [∗list] c ∈ cs, zapcore.coreWrites c)

theorem zapcore.loggedEntry_open (ce : Loc) (msg : GoString) (after : GoInterface) :
    zapcore.loggedEntry (GF := GF) ce msg after ⊢ ∃ (v : zap.zapcore.CheckedEntry) (cs : List GoInterface), ce ↦ v ∗
    ⌜v.dirty' = false ∧ v.after' = after ∧ cs.length ≤ 1 ∧ v.Entry'.Message' = msg⌝ ∗
    (⌜v.ErrorOutput' = GoInterface.nil⌝ ∨ zapcore.errSinkOk v.ErrorOutput') ∗
    v.before' ↦* ([] : List GoFunc) ∗ v.cores' ↦* cs ∗
    ownSliceCap GoInterface v.cores' (DFrac.own 1) ∗
    [∗list] c ∈ cs, zapcore.coreWrites c := by
  unfold zapcore.loggedEntry
  iintro H; iexact H

theorem zapcore.loggedEntry_intro (ce : Loc) (msg : GoString) (after : GoInterface)
    (v : zap.zapcore.CheckedEntry) (cs : List GoInterface) (hd : v.dirty' = false) (ha : v.after' = after)
    (hl : cs.length ≤ 1) (hm : v.Entry'.Message' = msg) :
    ce ↦ v ∗ (⌜v.ErrorOutput' = GoInterface.nil⌝ ∨ zapcore.errSinkOk v.ErrorOutput') ∗
      v.before' ↦* ([] : List GoFunc) ∗ v.cores' ↦* cs ∗ ownSliceCap GoInterface v.cores' (DFrac.own 1) ∗
      ([∗list] c ∈ cs, zapcore.coreWrites c) ⊢ zapcore.loggedEntry (GF := GF) ce msg after := by
  unfold zapcore.loggedEntry
  iintro ⟨H1, H2, H3, H4, H5, H6⟩
  iexists v, cs
  iframe
  ipureintro
  exact ⟨hd, ha, hl, hm⟩

/-- **`core` is a logging core that writes nothing below level `m`** (persistent). `Enabled(lvl)` answers
some boolean, true only at `m` and above; `Check` of a new entry returns nil or the entry to write.
`nopCore` meets it at every `m`; a core at level `m` meets it at `m`. -/
def zapcore.coreOk (m : Int) (core : GoInterface) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜core = GoInterface.ok ci⌝ ∗
    (∀ lvl : w8,
      {{ True }} (App (Val #(methods ci.ty go!"Enabled" ci.v)) (Val #lvl))
      {{ (b : Bool), RET #b; ⌜b = true → m ≤ sint.Z lvl⌝ }}) ∗
    (∀ ent : zap.zapcore.Entry,
      {{ True }}
        (App (App (Val #(methods ci.ty go!"Check" ci.v)) (Val #ent)) (Val #null))
      {{ (ce : Loc), RET #ce; ⌜ce = null⌝ ∨
          (⌜m ≤ sint.Z ent.Level'⌝ ∗ zapcore.loggedEntry ce ent.Message' GoInterface.nil) }}))

instance zapcore.coreOk_persistent (m : Int) (core : GoInterface) :
    Persistent (zapcore.coreOk (GF := GF) m core) := by
  unfold zapcore.coreOk; infer_instance

/-- **`e` is a level enabler that enables nothing below `m`** (persistent): what `NewCore` takes
(`zap.AtomicLevel` at level `m`). -/
def zapcore.enablerOk (m : Int) (e : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
    ∀ lvl : w8,
      {{ True }} (App (Val #(methods ei.ty go!"Enabled" ei.v)) (Val #lvl))
      {{ (b : Bool), RET #b; ⌜b = true → m ≤ sint.Z lvl⌝ }})

instance zapcore.enablerOk_persistent (m : Int) (e : GoInterface) :
    Persistent (zapcore.enablerOk (GF := GF) m e) := by
  unfold zapcore.enablerOk; infer_instance

/-- The core's contract at a value known to be a non-nil interface. -/
theorem zapcore.core_wp {m : Int} {ci : GoInterfaceOk} :
    zapcore.coreOk (GF := GF) m (GoInterface.ok ci) ⊢
      (∀ lvl : w8,
        {{ True }} (App (Val #(methods ci.ty go!"Enabled" ci.v)) (Val #lvl))
        {{ (b : Bool), RET #b; ⌜b = true → m ≤ sint.Z lvl⌝ }}) ∗
      (∀ ent : zap.zapcore.Entry,
        {{ True }}
          (App (App (Val #(methods ci.ty go!"Check" ci.v)) (Val #ent)) (Val #null))
        {{ (ce : Loc), RET #ce; ⌜ce = null⌝ ∨
            (⌜m ≤ sint.Z ent.Level'⌝ ∗ zapcore.loggedEntry ce ent.Message' GoInterface.nil) }}) := by
  unfold zapcore.coreOk
  iintro ⟨%ci', %h, #H1, #H2⟩
  cases h
  iframe #

/-- The two methods' triples give the contract. -/
theorem zapcore.coreOk_intro {m : Int} {ci : GoInterfaceOk} :
    (∀ lvl : w8,
        {{ True }} (App (Val #(methods ci.ty go!"Enabled" ci.v)) (Val #lvl))
        {{ (b : Bool), RET #b; ⌜b = true → m ≤ sint.Z lvl⌝ }}) ∗
      (∀ ent : zap.zapcore.Entry,
        {{ True }}
          (App (App (Val #(methods ci.ty go!"Check" ci.v)) (Val #ent)) (Val #null))
        {{ (ce : Loc), RET #ce; ⌜ce = null⌝ ∨
            (⌜m ≤ sint.Z ent.Level'⌝ ∗ zapcore.loggedEntry ce ent.Message' GoInterface.nil) }}) ⊢ zapcore.coreOk (GF := GF) m (GoInterface.ok ci) := by
  unfold zapcore.coreOk
  iintro ⟨#H1, #H2⟩
  iexists ci
  iframe #
  ipureintro; rfl

theorem zapcore.enablerOk_mono (m m' : Int) (e : GoInterface) (h : m' ≤ m) :
    zapcore.enablerOk (GF := GF) m e ⊢ zapcore.enablerOk m' e := by
  unfold zapcore.enablerOk
  iintro ⟨%ei, %he, #H⟩
  iexists ei
  isplitr
  · ipureintro; exact he
  iintro %l !> %Φ - HΦ
  wp_apply H as %b %hb
  iapply HΦ
  ipureintro
  intro hbt
  have := hb hbt
  omega

/-- The enabler's contract at a value known to be a non-nil interface. -/
theorem zapcore.enabler_wp {m : Int} {ei : GoInterfaceOk} :
    zapcore.enablerOk (GF := GF) m (GoInterface.ok ei) ⊢
      ∀ lvl : w8,
        {{ True }} (App (Val #(methods ei.ty go!"Enabled" ei.v)) (Val #lvl))
        {{ (b : Bool), RET #b; ⌜b = true → m ≤ sint.Z lvl⌝ }} := by
  unfold zapcore.enablerOk
  iintro ⟨%ei', %h, #H⟩
  cases h
  iexact H

/-- A core that writes nothing below `m` writes nothing below a lower level. -/
theorem zapcore.coreOk_mono (m m' : Int) (h : m' ≤ m) (core : GoInterface) :
    zapcore.coreOk (GF := GF) m core ⊢ zapcore.coreOk m' core := by
  unfold zapcore.coreOk
  iintro ⟨%ci, %hc, #HE, #HC⟩
  iexists ci
  isplitr
  · ipureintro; exact hc
  isplitl []
  · iintro %lvl !> %Φ - HΦ
    iapply HE $$ [//]
    iintro !> %b %hb
    iapply HΦ
    ipureintro; intro hh; have := hb hh; omega
  · iintro %ent !> %Φ - HΦ
    iapply HC $$ [//]
    iintro !> %ce Hce
    iapply HΦ
    icases Hce with (%hn | ⟨%hl, Hce⟩)
    · ileft; ipureintro; exact hn
    · iright; iframe; ipureintro; omega

end defs

end EtcdGrove
end Perennial
