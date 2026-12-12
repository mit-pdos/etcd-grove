/- Lean-first (no Rocq counterpart).

The proof of `writeFrame.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.writeFrame

public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Net.Spec.net.Conn__Write
public import Perennial.Spec.github_com.tchajed.marshal.WriteBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem writeFrame.wp_proof (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_WriteBytes : github_com.tchajed.marshal.WriteBytes.spec (GF := GF) (hG := hG)) :
    writeFrame.spec (GF := GF) (hG := hG) := by
  intro c cn s a P W0 body bd dq ed
  unfold net.isConn
  wp_start as ⟨⟨%t, %la, %ra, %Hct, #Hc⟩, Hb, #Hed, Htok, #HP⟩
  subst Hct
  ihave %Hlen := ownSlice_len $$ Hb
  ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  ihave %Hedt := net.edTyped_of_poll ed $$ [Hpoll Hed]
  · iframe Hpoll Hed
  wp_auto
  by_cases hbig : uint.Z (W64 1048576) < uint.Z body.len
  · -- too long: `errDecode`, nothing written
    rw [decide_eq_true hbig]
    icases errDecode_ok $$ Hpkg with ⟨%e, #He, %Hne, #Hok⟩
    wp_auto
    iapply HΦ
    iexists []
    rw [List.append_nil]
    iframe Hb Htok Hok
    ipureintro
    exact ⟨List.nil_prefix, fun h => absurd h Hne⟩
  rw [decide_eq_false hbig]
  have hfm : bd.length ≤ frameMax := by
    have : uint.Z (W64 1048576) = 1048576 := by decide
    unfold frameMax; word
  have hbl : body.len = W64 (bd.length : Int) := by word
  wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 8 + body.len)) as %f ⟨Hf, Hfc, -⟩
  ihave Hfc := ownSliceCapZero_ownSliceCap $$ Hfc
  wp_apply wp_putInt f [] body.len (by simp) $$ [Hf Hfc] as %f1 ⟨Hf, Hfc⟩
  · iframe Hfc; simp only [List.replicate]; iexact Hf
  wp_apply wp_WriteBytes f1 _ body dq bd $$ [Hf Hfc Hb] as %f2 ⟨Hf, Hfc, Hb⟩
  · iframe Hf Hfc Hb
  have hfr : [] ++ u64Le body.len ++ bd = frame bd := by
    rw [hbl]; simp [frame]
  rw [hfr]
  wp_auto
  wp_apply wp_Write t cn s a la ra f2 (frame bd) (DFrac.own 1) ed (writeP cn s P W0)
      $$ [Hf Htok] as %n %err ⟨%w, %res, Htok, Hf, %Hw, #HE⟩
  · (try iframe Hpoll); iframe Hc Hf Hed
    isplitl [Htok]
    · iapply writeP_init $$ Htok
    · iapply write_acc cn s P W0 (frame bd)
      imodintro; iapply HP; ipureintro; exact hfm
  unfold writeP
  obtain ⟨hw, -, hnone, -⟩ := Hw
  iapply HΦ
  iexists w
  iframe Hb Htok
  cases res with
  | none =>
    iunfold net.resErr at HE
    icases HE with %He
    subst He
    isplitr
    · iapply errOk_nil
    ipureintro
    exact ⟨hw, fun _ => ⟨hnone rfl, hfm⟩⟩
  | some k =>
    icases resErr_errOk k _ _ _ _ _ err Hedt $$ [HE Hsys] with ⟨%Hne, #Hok⟩
    · iframe HE Hsys
    iframe Hok
    ipureintro
    exact ⟨hw, fun h => absurd h Hne⟩

end proof

end github_com.armon.go_chord

end Perennial
