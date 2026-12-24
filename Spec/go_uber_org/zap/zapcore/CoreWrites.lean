/-
The contract of a zapcore `Core` that writes from some level up (p2-su-zap, 2026-12-24; `notes/real-startup-plan.md`, piece C): what
`zap.Config.Build` makes, an `ioCore` and the sampler around it, and what its encoder and sink owe. What `Logger.Fatal` runs on such a
logger; the other methods need only `zapcore.fatalOnly`.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.fmt.ErrorOk
public import Perennial.Proof.fmt.Args
public import Spec.go_uber_org.zap.buffer.Defs
public import Spec.go_uber_org.zap.zapcore.CoreOk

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

/-- **`core.Write` encodes and writes an entry whose fields are `fieldsOk`** (persistent): it gives them back and returns nil or
an error `fmt` can print. -/
def zapcore.coreWrites (core : GoInterface) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜core = GoInterface.ok ci⌝ ∗
    ∀ (ent : zap.zapcore.Entry) (fields : GoSlice) (fs : List zap.zapcore.Field) (dq : DFrac) (R : IProp GF),
      {{ zapcore.fieldsOk R dq fields fs }}
        (App (App (Val #(methods ci.ty go!"Write" ci.v)) (Val #ent)) (Val #fields))
      {{ (err : GoInterface), RET #err; zapcore.fieldsOk R dq fields fs ∗ fmtErrorOkOrNil err }})

instance zapcore.coreWrites_persistent (core : GoInterface) :
    Persistent (zapcore.coreWrites (GF := GF) core) := by
  unfold zapcore.coreWrites; infer_instance

/-- **`e` is a sink zap writes to** (persistent; a core's output, a logger's `ErrorOutput`): `Write` reads the bytes it is
given, and returns nil or an error `fmt` can print; `Sync` returns. -/
def zapcore.errSinkOk (e : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
    □ fmt.writeSpec ei iprop(True) (fun _ _ err => fmtErrorOkOrNil err) ∗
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

theorem zapcore.errSink_Write {ei : GoInterfaceOk} :
    zapcore.errSinkOk (GF := GF) (GoInterface.ok ei) ⊢
      □ fmt.writeSpec ei iprop(True) (fun _ _ err => fmtErrorOkOrNil err) := by
  unfold zapcore.errSinkOk
  iintro ⟨%ei', %he, #H, -⟩
  injection he with he'
  subst he'
  iexact H

theorem zapcore.errSinkOk_intro (ei : GoInterfaceOk) :
    □ fmt.writeSpec ei iprop(True) (fun _ _ err => fmtErrorOkOrNil err) ∗
      {{ True }} (App (Val #(methods ei.ty go!"Sync" ei.v)) (Val #())) {{ (err : GoInterface), RET #err; True }} ⊢
      zapcore.errSinkOk (GF := GF) (GoInterface.ok ei) := by
  unfold zapcore.errSinkOk
  iintro ⟨#H, #H2⟩
  iexists _
  isplitr
  · ipureintro; rfl
  iframe #

/-! ### The encoder -/

/-- `enc.AppendString`, all that etcd's encoding functions call, keeps `I` (persistent). -/
def zapcore.appendsTo (I : IProp GF) (enc : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜enc = GoInterface.ok ei⌝ ∗
    ∀ s : GoString, {{ I }} (App (Val #(methods ei.ty go!"AppendString" ei.v)) (Val #s)) {{ RET #(); I }})

/-- **The encoding function `f` is safe on `x`** (persistent; an `EncoderConfig`'s `EncodeLevel`, `EncodeCaller`, ...): called with
any encoder whose `AppendString` works, it returns. A nil function is not. -/
def zapcore.encFnOk (f : GoFunc) (x : val) : IProp GF :=
  iprop(□ ∀ (I : IProp GF) (enc : GoInterface), zapcore.appendsTo I enc -∗
    {{ I }} (App (App (Val #f) (Val x)) (Val #enc)) {{ RET #(); I }})

/-- **An encoder configuration every entry can be encoded with** (persistent): the functions `EncodeEntry` calls are safe.
`EncodeCaller` is called whenever `CallerKey` is set, nil or not (`zapcore/json_encoder.go`); a nil `EncodeLevel`, `EncodeName` or
`EncodeDuration` has a fallback; `EncodeTime` is called when `TimeKey` is set, and `newEncoder` refuses a nil one then. -/
def zapcore.encCfgOk (cfg : zap.zapcore.EncoderConfig) : IProp GF :=
  iprop((⌜cfg.LevelKey' = go!"" ∨ cfg.EncodeLevel' = func.nil⌝ ∨ ∀ x : w8, zapcore.encFnOk cfg.EncodeLevel' #x) ∗
    (⌜cfg.TimeKey' = go!""⌝ ∨ ⌜cfg.EncodeTime' ≠ func.nil⌝ ∗ ∀ x : time.Time, zapcore.encFnOk cfg.EncodeTime' #x) ∗
    (⌜cfg.NameKey' = go!"" ∨ cfg.EncodeName' = func.nil⌝ ∨ ∀ x : GoString, zapcore.encFnOk cfg.EncodeName' #x) ∗
    (⌜cfg.CallerKey' = go!""⌝ ∨ ∀ x : zap.zapcore.EntryCaller, zapcore.encFnOk cfg.EncodeCaller' #x) ∗
    (⌜cfg.EncodeDuration' = func.nil⌝ ∨ ∀ x : time.Duration, zapcore.encFnOk cfg.EncodeDuration' #x))

/-- **`enc` encodes every entry whose fields are `fieldsOk`** (persistent): `EncodeEntry` gives the fields back, and returns a buffer
or an error `fmt` can print. -/
def zapcore.encoderOk (enc : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜enc = GoInterface.ok ei⌝ ∗
    ∀ (ent : zap.zapcore.Entry) (fields : GoSlice) (fs : List zap.zapcore.Field) (dq : DFrac) (R : IProp GF),
      {{ zapcore.fieldsOk R dq fields fs }}
        (App (App (Val #(methods ei.ty go!"EncodeEntry" ei.v)) (Val #ent)) (Val #fields))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); zapcore.fieldsOk R dq fields fs ∗
          ((⌜err = GoInterface.nil⌝ ∗ zap.ownBuffer b) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err)) }})

/-- **`enc` is the encoder `newJSONEncoder` made of `cfg`** (persistent), never written: a `*jsonEncoder` that holds `cfg`, its
line ending and reflection encoder filled in, and a buffer. -/
def zapcore.isJSONEncoder (cfg : zap.zapcore.EncoderConfig) (enc : GoInterface) : IProp GF :=
  iprop(∃ (l b : Loc) (cfg' : zap.zapcore.EncoderConfig) (v : zap.buffer.Buffer) (bs : List w8),
    ⌜enc = interface.mkOk (go.GoType.PointerType zap.zapcore.jsonEncoder.ty) #l ∧ l ≠ null ∧
      cfg' = { cfg with LineEnding' := cfg'.LineEnding', NewReflectedEncoder' := cfg'.NewReflectedEncoder' }⌝ ∗
    (∃ c : Loc, l.[zap.zapcore.jsonEncoder, go!"EncoderConfig"] ↦□ c ∗ c ↦□ cfg') ∗
    (∃ sp : Bool, l.[zap.zapcore.jsonEncoder, go!"spaced"] ↦□ sp) ∗
    l.[zap.zapcore.jsonEncoder, go!"openNamespaces"] ↦□ (0 : w64) ∗
    l.[zap.zapcore.jsonEncoder, go!"buf"] ↦□ b ∗ b ↦□ v ∗ v.bs' ↦*□ bs)

instance zapcore.appendsTo_persistent (I : IProp GF) (enc : GoInterface) : Persistent (zapcore.appendsTo (GF := GF) I enc) := by
  unfold zapcore.appendsTo; infer_instance
instance zapcore.encFnOk_persistent (f : GoFunc) (x : val) : Persistent (zapcore.encFnOk (GF := GF) f x) := by
  unfold zapcore.encFnOk; infer_instance
instance zapcore.encCfgOk_persistent (cfg : zap.zapcore.EncoderConfig) : Persistent (zapcore.encCfgOk (GF := GF) cfg) := by
  unfold zapcore.encCfgOk; infer_instance
instance zapcore.encoderOk_persistent (enc : GoInterface) : Persistent (zapcore.encoderOk (GF := GF) enc) := by
  unfold zapcore.encoderOk; infer_instance
instance zapcore.isJSONEncoder_persistent (cfg : zap.zapcore.EncoderConfig) (enc : GoInterface) :
    Persistent (zapcore.isJSONEncoder (GF := GF) cfg enc) := by
  unfold zapcore.isJSONEncoder; infer_instance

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
