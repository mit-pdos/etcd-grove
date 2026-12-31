/-
Proof of `Spec/k8s_io/klog/v2/loggingT__printfDepth.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.loggingT__printfDepth
public import Spec.k8s_io.klog.v2.loggingT__header
public import Spec.k8s_io.klog.v2.loggingT__output
public import Proof.k8s_io.klog.v2.ArgsLend
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.bytes.BufferWriter
public import Perennial.Proof.fmt.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- klog's line buffer as `Fprintf`'s writer: its `Write` is its `bytes.Buffer`'s. -/
theorem klog.buffer_writeSpec (b : Loc) (bs : List w8) :
    ⊢ _root_.Perennial.fmt.writeSpec (GF := GF) ⟨go.GoType.PointerType k8s_io.klog.v2.internal.buffer.Buffer.ty, #b⟩
      (k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b bs) (fun s _ _ => k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b (bs ++ s)) := by
  unfold _root_.Perennial.fmt.writeSpec k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn
  iintro %sl %s %Φ ⟨Hb, Ht⟩ Hsl HΦ
  dsimp only
  wp_method_call
  wp_auto
  wp_apply bytes.Buffer.wp_Write _ bs sl (DFrac.own 1) s $$ [$Hb $Hsl] as ⟨Hb, Hsl⟩
  try wp_auto
  iapply HΦ $$ Hsl
  iframe Hb Ht

/-- `Bytes()` with the buffer's cell kept: `buf.Bytes()[buf.Len()-1]` reads the buffer while it holds the slice. -/
theorem bytes.Buffer.Bytes.wp_proofRaw (l : Loc) (b : bytes.Buffer) (all : List w8)
    (hoff : 0 ≤ sint.Z b.off' ∧ sint.nat b.off' ≤ all.length) :
    {{ (l ↦ b : IProp GF) ∗ b.buf' ↦* all }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Bytes")) (Val #()))
    {{ (s : GoSlice), RET #s; ⌜s.len = b.buf'.len - b.off'⌝ ∗ l ↦ b ∗ s ↦* all.drop (sint.nat b.off') ∗
        (s ↦* all.drop (sint.nat b.off') -∗ b.buf' ↦* all) }} := by
  wp_start as ⟨Hl, Hbuf⟩
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at hoff Hlen Hwf ⊢
  iStructNamed Hl
  wp_auto
  have Hb : 0 ≤ sint.Z off ∧ sint.Z off ≤ sint.Z bb.len ∧ sint.Z bb.len ≤ sint.Z bb.cap :=
    ⟨hoff.1, by word, Hwf.2⟩
  simp only [Hb, _root_.and_self, ↓reduceIte]
  icases (ownSlice_split_all off bb _ _ ⟨hoff.1, by word⟩).1 $$ Hbuf with ⟨Hbuf1, Hbuf2⟩
  wp_auto
  iapply HΦ
  iframe Hbuf2
  isplitr
  · ipureintro; rfl
  isplitr [Hbuf1]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iintro Hbuf2
  iapply (ownSlice_split_all off bb _ _ ⟨hoff.1, by word⟩).2
  iframe Hbuf1 Hbuf2

theorem klog.loggingT.printfDepth.wp_proof [HasExt reflectExt]
    (wp_header : klog.loggingT.header.spec (GF := GF) (hG := hG))
    (wp_output : klog.loggingT.output.spec (GF := GF) (hG := hG)) :
    klog.loggingT.printfDepth.spec (GF := GF) (hG := hG) := by
  intro s depth f args xs dq hs
  wp_start as ⟨Hargs, Hok⟩
  ihave #Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogInit at Hk
  icases Hk with ⟨-, -, #Hlogger, -, #Hfilter, #Hskip, #Hadd, #Hstd, #Hleg, #Htl, #Hnow, -⟩
  try wp_auto
  wp_apply wp_header s depth (by rcases hs with rfl | rfl <;> decide) as %b %h %file %line ⟨%hne, Hb⟩
  try wp_auto
  icases klog.argsOk_lend f xs $$ Hok with ⟨%B, Hok, Hown, Hback⟩
  wp_apply fmt.wp_Fprintf_bytes B (DFrac.own 1) _ f args xs dq (k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b h) (fun s _ _ => k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b (h ++ s))
    $$ [$Hargs $Hown $Hok $Hb] as %n %err ⟨Hargs, Hown, %r, -, Hb⟩
  · iexists _
    isplitr
    · ipureintro; rfl
    iapply klog.buffer_writeSpec
  have hne' : h ++ r ≠ [] := by simp [hne]
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn at Hb
  iunfold bytes.ownBuffer at Hb
  icases Hb with ⟨⟨%bb, %all, Hl, Hbuf, Hcap, %hoff⟩, Ht⟩
  ihave %hlen := ownSlice_len $$ Hbuf
  try wp_auto
  wp_apply bytes.Buffer.Bytes.wp_proofRaw _ bb all ⟨hoff.1, hoff.2.1⟩ $$ [$Hl $Hbuf] as %sl ⟨%hsl, Hl, Hsl, Hbuf⟩
  try wp_auto
  wp_apply bytes.Buffer.wp_Len _ bb (DFrac.own 1) $$ [$Hl] as Hl
  try wp_auto
  -- the last byte of the line, which is not empty: it starts with the header
  have hl2 : (h ++ r).length = all.length - sint.nat bb.off' := by rw [hoff.2.2, List.length_drop]
  have hl3 : 0 < (h ++ r).length := List.length_pos_iff.2 hne'
  have hidx : 0 ≤ sint.Z (bb.buf'.len - bb.off' - W64 1) ∧ sint.Z (bb.buf'.len - bb.off' - W64 1) < sint.Z sl.len := by
    rw [hsl]; constructor <;> word
  have hlt : (sint.Z (bb.buf'.len - bb.off' - W64 1)).toNat < (all.drop (sint.nat bb.off')).length := by
    rw [List.length_drop]; word
  rw [ite_eq_left hidx]
  wp_apply wp_load_slice_index sl (sint.Z (bb.buf'.len - bb.off' - W64 1)) _ _ _ hidx.1 $$ [$Hsl] as Hsl
  · ipureintro; exact List.getElem?_eq_getElem hlt
  ihave Hb : (bytes.ownBuffer (structFieldRef k8s_io.klog.v2.internal.buffer.Buffer go!"Buffer" b) (h ++ r) : IProp GF) $$ [Hl Hsl Hbuf Hcap]
  · unfold bytes.ownBuffer
    iexists bb, all
    iframe Hl Hcap
    isplitl
    · iapply Hbuf $$ Hsl
    ipureintro; exact hoff
  generalize (all.drop (sint.nat bb.off'))[(sint.Z (bb.buf'.len - bb.off' - W64 1)).toNat] = c
  by_cases hc : c = W8 10
  · subst hc
    simp only [decide_true, Bool.not_true]
    try wp_auto
    wp_apply wp_output s b (h ++ r) depth file line hs $$ [$Hstd $Hleg $Htl Hb Ht]
    · unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn; iframe Hb Ht
    try wp_auto
    iapply HΦ
    iframe Hargs
    iapply Hback $$ Hown
  · simp only [hc, decide_false, Bool.not_false]
    try wp_auto
    wp_apply bytes.Buffer.wp_WriteByte $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_output s b (h ++ r ++ [W8 10]) depth file line hs $$ [$Hstd $Hleg $Htl Hb Ht]
    · unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn; iframe Hb Ht
    try wp_auto
    iapply HΦ
    iframe Hargs
    iapply Hback $$ Hown

end proof

end EtcdGrove
end Perennial
