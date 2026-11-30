/-
Lean-first (no Rocq counterpart).

# The report service's wire values (#68 H2, 2026-11-30)

The traced deployment's generated net/rpc codec (`examples/antithesis/rpc_gen.go`, by
`models/net/rpc/rpcgen.py` from `rpc.toml`) carries the kit's raft RPCs and API calls (the same Go
types as the kit's: `hraftnet/rpctransport/WireEnc.lean`, `hraftnet/ApiWire.lean`) and the collector's
report service: `Collector.Report(*tracer.Report, *tracer.Ack)`. This file holds the latter's wire
values, in `WireEnc.lean`'s format, as pure functions of the checker's Lean records
(`check/Tla/Types.lean`'s `Event`, `Req`, `Resp`, `Entry`, `Scalar`), and the ownership of the Go
structs by those records, by `check/Rep.lean`'s relations (`eventRel`, `respRel`, `scalarRel`,
`entryRel`, and `reqRO`'s fields):

* a Go `int` (a `w64`, read signed: `sint.Z`) is sent as the `uint64` of its bits: the record's `Int`
  `x` as `fInt x` (`fU64 (W64 x)`); a `uint32` (`Has`, `Bad`, read unsigned) as its `uint64`: the
  record's `Nat` `n` as `fN32 n` (`fU32 (W32 n)`);
* a `[]check.Entry` is its count and its entries (`fLog`), as `fEnts`;
* a report is `ReportV` (its numbering, a Go `uint64` each, and its event), an answer `AckV`.

A record's encoding decodes back to it only when its numbers fit their Go types (`intW`: a 64-bit
signed integer; `n32W`: a 32-bit unsigned one): `wireEvent`, ..., which every record a Go struct
holds meets (`eventOwn_wire`, ...). The conjuncts of `wireX` are `X`'s fields of kinds `uint32`,
`int`, struct and `[]Entry`, in the Go struct's order; those of `xRel` (the pure part of `xOwn`), its
fields but the owned ones (`[]Entry`, `Req`), in the Go struct's order (as Rep's `eventRel`): the codec
generator (`etc/dsv/tools/hraft-codec.py`) relies on both orders.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.CodecLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft.examples.antithesis

open github_com.hashicorp.raft.examples.hraftnet.rpctransport
open EtcdGrove.HraftCheck (Event Req Resp Scalar eventRel respRel scalarRel entryRel logRO reqRO)

/-! ## The encodings -/

/-- A `uint32`. -/
def fU32 (x : w32) : List w8 := fld (decide (x ≠ W32 0)) (encU64 (W64 (uint.Z x)))

/-- A Go `int` field holding `x`. -/
def fInt (x : Int) : List w8 := fU64 (W64 x)

/-- A Go `uint32` field holding `n`. -/
def fN32 (n : Nat) : List w8 := fU32 (W32 (n : Int))

/-- A `check.Entry`. -/
def encCEntry (e : EtcdGrove.HraftCheck.Entry) : List w8 := strct [fInt e.term, fStr e.type, fStr e.value]

/-- A `[]check.Entry` field. -/
def fLog (l : List EtcdGrove.HraftCheck.Entry) : List w8 :=
  fld (decide (l ≠ [])) (encU64 (W64 l.length) ++ (l.map encCEntry).flatten)

/-- A `check.Scalar`. -/
def encScalar (v : Scalar) : List w8 := strct [fBool v.isStr, fStr v.str, fInt v.int]

/-- A `check.Req`. -/
def encReq (r : Req) : List w8 :=
  strct [fN32 r.has, fN32 r.bad, fInt r.term, fInt r.lastLogIndex, fInt r.lastLogTerm,
    fInt r.prevLogIndex, fInt r.prevLogTerm, fLog r.entries, fInt r.commit, fInt r.index,
    fInt r.lastTerm]

/-- A `check.Resp`. -/
def encResp (r : Resp) : List w8 :=
  strct [fN32 r.has, fN32 r.bad, fBool r.granted, fBool r.success, fInt r.term]

/-- A `check.Event`. -/
def encEvent (ev : Event) : List w8 :=
  strct [fN32 ev.has, fN32 ev.bad, fStr ev.e, fStr ev.node, fInt ev.term, fInt ev.voteTerm,
    fStr ev.voteFor, fInt ev.lastIndex, fInt ev.lastTerm, fInt ev.snapIndex, fInt ev.snapTerm,
    fInt ev.firstIndex, fStr ev.key, fStruct (encScalar ev.value), fInt ev.first, fLog ev.entries,
    fInt ev.frm, fInt ev.to, fStr ev.role, fStr ev.kind, fStr ev.peer, fStr ev.src,
    fStruct (encReq ev.req), fStruct (encResp ev.resp), fInt ev.commit, fInt ev.index,
    fStruct (encCEntry ev.entry)]

/-- A `tracer.Report`: a node's report, numbered (node, generation, sequence number). -/
structure ReportV where
  node : w64
  gen : w64
  seq : w64
  ev : Event

def encReport (v : ReportV) : List w8 :=
  tagged go!"github.com/hashicorp/raft/examples/antithesis/tracer.Report"
    (strct [fU64 v.node, fU64 v.gen, fU64 v.seq, fStruct (encEvent v.ev)])

/-- A `tracer.Ack`: the collector's answer. -/
structure AckV where
  accepted : Bool

def encAck (v : AckV) : List w8 :=
  tagged go!"github.com/hashicorp/raft/examples/antithesis/tracer.Ack" (strct [fBool v.accepted])

theorem fInt_sint (a : w64) : fInt (sint.Z a) = fU64 a := by
  unfold fInt; rw [show W64 (sint.Z a) = a by word]

theorem fN32_uint (a : w32) : fN32 (uint.nat a) = fU32 a := by
  unfold fN32; rw [show W32 ((uint.nat a : Nat) : Int) = a by word]

/-! ## The values that fit their Go types -/

/-- A 64-bit signed integer (a Go `int`). -/
def intW (x : Int) : Prop := -2 ^ 63 ≤ x ∧ x < 2 ^ 63

/-- A 32-bit unsigned integer (a Go `uint32`). -/
def n32W (n : Nat) : Prop := n < 2 ^ 32

def wireScalar (v : Scalar) : Prop := intW v.int

def wireCEntry (e : EtcdGrove.HraftCheck.Entry) : Prop := intW e.term

def wireLog (l : List EtcdGrove.HraftCheck.Entry) : Prop := ∀ e ∈ l, wireCEntry e

def wireReq (r : Req) : Prop :=
  n32W r.has ∧ n32W r.bad ∧ intW r.term ∧ intW r.lastLogIndex ∧ intW r.lastLogTerm ∧
  intW r.prevLogIndex ∧ intW r.prevLogTerm ∧ wireLog r.entries ∧ intW r.commit ∧ intW r.index ∧
  intW r.lastTerm

def wireResp (r : Resp) : Prop := n32W r.has ∧ n32W r.bad ∧ intW r.term

def wireEvent (ev : Event) : Prop :=
  n32W ev.has ∧ n32W ev.bad ∧ intW ev.term ∧ intW ev.voteTerm ∧ intW ev.lastIndex ∧
  intW ev.lastTerm ∧ intW ev.snapIndex ∧ intW ev.snapTerm ∧ intW ev.firstIndex ∧
  wireScalar ev.value ∧ intW ev.first ∧ wireLog ev.entries ∧ intW ev.frm ∧ intW ev.to ∧
  wireReq ev.req ∧ wireResp ev.resp ∧ intW ev.commit ∧ intW ev.index ∧ wireCEntry ev.entry

/-- A report whose numbers fit their Go types. -/
def wireReport (v : ReportV) : Prop := wireEvent v.ev

theorem sint_W64 (x : Int) (h : intW x) : sint.Z (W64 x) = x := by
  unfold intW at h
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  rw [Int.bmod_def]
  split <;> omega

theorem uint_W32 (n : Nat) (h : n32W n) : uint.nat (W32 (n : Int)) = n := by
  unfold n32W at h
  word

theorem intW_sint (a : w64) : intW (sint.Z a) := by
  unfold intW; word

theorem n32W_uint (a : w32) : n32W (uint.nat a) := by
  unfold n32W; word

/-! ## Ownership of the structs, by their values -/

section own
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A Go `Scalar` (a value: no slice in it). -/
def scalarOwn (g : check.Scalar) (_dq : DFrac) (v : Scalar) : IProp GF := iprop(⌜scalarRel g v⌝)

/-- A Go `Entry`. -/
def cEntryOwn (g : check.Entry) (_dq : DFrac) (e : EtcdGrove.HraftCheck.Entry) : IProp GF :=
  iprop(⌜entryRel g e⌝)

/-- A Go `[]Entry`. -/
def logOwn (sl : GoSlice) (dq : DFrac) (l : List EtcdGrove.HraftCheck.Entry) : IProp GF :=
  iprop(∃ gs : List check.Entry, sl ↦*{dq} gs ∗ [∗list] g;e ∈ gs;l, cEntryOwn g dq e)

/-- A Go `Resp`. -/
def respOwn (g : check.Resp) (_dq : DFrac) (r : Resp) : IProp GF := iprop(⌜respRel g r⌝)

/-- A Go `Req`'s fields but its entries (`reqRO`'s). -/
def reqRel (g : check.Req) (r : Req) : Prop :=
  uint.nat g.Has' = r.has ∧ uint.nat g.Bad' = r.bad ∧ sint.Z g.Term' = r.term ∧
  sint.Z g.LastLogIndex' = r.lastLogIndex ∧ sint.Z g.LastLogTerm' = r.lastLogTerm ∧
  sint.Z g.PrevLogIndex' = r.prevLogIndex ∧ sint.Z g.PrevLogTerm' = r.prevLogTerm ∧
  sint.Z g.Commit' = r.commit ∧ sint.Z g.Index' = r.index ∧ sint.Z g.LastTerm' = r.lastTerm

/-- A Go `Req`. -/
def reqOwn (g : check.Req) (dq : DFrac) (r : Req) : IProp GF :=
  iprop(⌜reqRel g r⌝ ∗ logOwn g.Entries' dq r.entries)

/-- A Go `Event`. -/
def eventOwn (g : check.Event) (dq : DFrac) (ev : Event) : IProp GF :=
  iprop(⌜eventRel g ev⌝ ∗ logOwn g.Entries' dq ev.entries ∗ reqOwn g.Req' dq ev.req)

/-- A Go `tracer.Report`'s numbering. -/
def reportRel (w : tracer.Report) (v : ReportV) : Prop :=
  w.Node' = v.node ∧ w.Gen' = v.gen ∧ w.Seq' = v.seq

/-- A Go `tracer.Report`. -/
def reportOwn (w : tracer.Report) (dq : DFrac) (v : ReportV) : IProp GF :=
  iprop(⌜reportRel w v⌝ ∗ eventOwn w.Ev' dq v.ev)

/-- A Go `tracer.Ack`. -/
def ackRel (w : tracer.Ack) (v : AckV) : Prop := w.Accepted' = v.accepted

def ackOwn (w : tracer.Ack) (_dq : DFrac) (v : AckV) : IProp GF := iprop(⌜ackRel w v⌝)

/-! ### A Go struct's record fits its Go types -/

theorem forall2_of_idx {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ (k : Nat) (x : α) (y : β), l1[k]? = some x → l2[k]? = some y → R x y) → List.Forall₂ R l1 l2
  | [], [], _, _ => List.Forall₂.nil
  | x :: l1, y :: l2, hl, h =>
    List.Forall₂.cons (h 0 x y rfl rfl)
      (forall2_of_idx R l1 l2 (by simpa using hl) (fun k a b ha hb => h (k + 1) a b ha hb))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The entries a `logOwn` holds, related one by one (`Rep`'s `logRO` form). -/
theorem logOwn_forall2 (gs : List check.Entry) (l : List EtcdGrove.HraftCheck.Entry) (dq : DFrac) :
    ([∗list] g;e ∈ gs;l, cEntryOwn (GF := GF) g dq e) ⊢ ⌜List.Forall₂ entryRel gs l⌝ := by
  unfold cEntryOwn
  iintro H
  ihave %Hp := (BigSepL2.bigSepL2_pure (PROP := IProp GF) (φ := fun _ g e => entryRel g e)).1 $$ H
  ipureintro
  exact forall2_of_idx _ gs l Hp.1 (fun k x y hx hy => Hp.2 k x y hx hy)

theorem wireLog_of_forall2 (gs : List check.Entry) (l : List EtcdGrove.HraftCheck.Entry)
    (h : List.Forall₂ entryRel gs l) : wireLog l := by
  induction h with
  | nil => intro e he; cases he
  | cons hxy _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · unfold wireCEntry; rw [← hxy.1]; exact intW_sint _
    · exact ih e he

theorem logOwn_wire (sl : GoSlice) (dq : DFrac) (l : List EtcdGrove.HraftCheck.Entry) :
    logOwn (GF := GF) sl dq l ⊢ ⌜wireLog l⌝ := by
  unfold logOwn
  iintro ⟨%gs, -, H⟩
  ihave %Hf := logOwn_forall2 gs l dq $$ H
  ipureintro
  exact wireLog_of_forall2 gs l Hf

theorem reqOwn_wire (g : check.Req) (dq : DFrac) (r : Req) :
    reqOwn (GF := GF) g dq r ⊢ ⌜wireReq r⌝ := by
  unfold reqOwn
  iintro ⟨%Hr, Hl⟩
  ihave %Hw := logOwn_wire _ _ _ $$ Hl
  ipureintro
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Hw, ?_, ?_, ?_⟩
  · rw [← h0]; exact n32W_uint _
  · rw [← h1]; exact n32W_uint _
  · rw [← h2]; exact intW_sint _
  · rw [← h3]; exact intW_sint _
  · rw [← h4]; exact intW_sint _
  · rw [← h5]; exact intW_sint _
  · rw [← h6]; exact intW_sint _
  · rw [← h7]; exact intW_sint _
  · rw [← h8]; exact intW_sint _
  · rw [← h9]; exact intW_sint _

theorem eventOwn_wire (g : check.Event) (dq : DFrac) (ev : Event) :
    eventOwn (GF := GF) g dq ev ⊢ ⌜wireEvent ev⌝ := by
  unfold eventOwn
  iintro ⟨%Hr, Hl, Hq⟩
  ihave %Hwl := logOwn_wire _ _ _ $$ Hl
  ihave %Hwq := reqOwn_wire _ _ _ $$ Hq
  ipureintro
  unfold eventRel at Hr
  obtain ⟨h0, h1, -, -, h4, h5, -, h7, h8, h9, h10, h11, -, h13, h14, h15, h16, -, -, -, -, h21, h22,
    h23, h24⟩ := Hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Hwl, ?_, ?_, Hwq, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; exact n32W_uint _
  · rw [← h1]; exact n32W_uint _
  · rw [← h4]; exact intW_sint _
  · rw [← h5]; exact intW_sint _
  · rw [← h7]; exact intW_sint _
  · rw [← h8]; exact intW_sint _
  · rw [← h9]; exact intW_sint _
  · rw [← h10]; exact intW_sint _
  · rw [← h11]; exact intW_sint _
  · unfold wireScalar; rw [← h13.2.2]; exact intW_sint _
  · rw [← h14]; exact intW_sint _
  · rw [← h15]; exact intW_sint _
  · rw [← h16]; exact intW_sint _
  · unfold wireResp
    exact ⟨by rw [← h21.1]; exact n32W_uint _, by rw [← h21.2.1]; exact n32W_uint _,
      by rw [← h21.2.2.2.2]; exact intW_sint _⟩
  · rw [← h22]; exact intW_sint _
  · rw [← h23]; exact intW_sint _
  · unfold wireCEntry; rw [← h24.1]; exact intW_sint _

theorem reportOwn_wire (w : tracer.Report) (dq : DFrac) (v : ReportV) :
    reportOwn (GF := GF) w dq v ⊢ ⌜wireReport v⌝ := by
  unfold reportOwn wireReport
  iintro ⟨-, He⟩
  iapply eventOwn_wire $$ He

end own

section persist
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-! ### A decoded event, made read-only (`Rep`'s `eventRO`) -/

theorem logOwn_persist (sl : GoSlice) (dq : DFrac) (l : List EtcdGrove.HraftCheck.Entry) :
    logOwn (GF := GF) sl dq l ⊢ |==> logRO sl l := by
  unfold logOwn logRO
  iintro ⟨%gs, Hs, H⟩
  ihave %Hf := logOwn_forall2 gs l dq $$ H
  imod ownSlice_persist $$ Hs with #Hs
  imodintro
  iexists gs
  iframe Hs
  ipureintro; exact Hf

theorem reqOwn_persist (g : check.Req) (dq : DFrac) (r : Req) :
    reqOwn (GF := GF) g dq r ⊢ |==> reqRO g r := by
  unfold reqOwn reqRO
  iintro ⟨%Hr, Hl⟩
  imod logOwn_persist $$ Hl with #Hl
  imodintro
  iframe Hl
  ipureintro; exact Hr

/-- A decoded event, made read-only (with its pointer made read-only, `ipersist`: `Rep`'s
`eventRO`). -/
theorem eventOwn_persist (g : check.Event) (dq : DFrac) (ev : Event) :
    eventOwn (GF := GF) g dq ev ⊢
      |==> (⌜eventRel g ev⌝ ∗ logRO (GF := GF) g.Entries' ev.entries ∗ reqRO (GF := GF) g.Req' ev.req) := by
  unfold eventOwn
  iintro ⟨%Hr, Hl, Hq⟩
  imod logOwn_persist $$ Hl with #Hl
  imod reqOwn_persist $$ Hq with #Hq
  imodintro
  iframe Hl Hq
  ipureintro; exact Hr

end persist

end github_com.hashicorp.raft.examples.antithesis

end Perennial
