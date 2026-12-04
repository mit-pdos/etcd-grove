/-
The proof of `grpc.errCodeString` (`Spec/google_golang_org/grpc/errCodeString.lean`): `http2ErrCodeNames`'
slice from grpc's package fact (`grpcInit`), its length 14 and the element at `c`, or `fmt.Sprintf`'s
`%x` of the `uint32`.
-/
module

public import Spec.google_golang_org.grpc.errCodeString
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.errCodeString.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    grpc.errCodeString.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%sl, #Hg, #Hsl⟩, -⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  obtain ⟨Hl1, Hl2⟩ := Hsll
  have hlen : sint.Z sl.len = 14 := by
    rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrCodeNames_length] at Hl1
    unfold sint.nat at Hl1
    have e : sint.Z sl.len = BitVec.toInt sl.len := rfl
    omega
  (try wp_auto)
  rw [hlen]
  by_cases hc : uint.Z c < 14
  · have hc' : uint.Z c < uint.Z (W32 14) := by word
    have hcn : uint.nat c < 14 := by word
    have hi : sint.Z (W64 (uint.Z c)) = uint.Z c := by word
    rw [decide_eq_true hc']
    (try wp_auto)
    obtain ⟨x, hx⟩ : ∃ x, _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrCodeNames[uint.nat c]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by
        rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrCodeNames_length]; exact hcn)⟩
    rw [hi, hlen, ite_eq_left_of_eq_true _ _ (eq_true (by word : 0 ≤ uint.Z c ∧ uint.Z c < 14))]
    wp_apply (wp_load_slice_index (V := GoString) sl (uint.Z c) _ DFrac.discard x (by word)) $$ [$Hsl] as -
    · ipureintro; simpa [uint.nat] using hx
    (try wp_auto)
    iapply HΦ
    ipureintro
    exact Or.inl ⟨hcn, hx⟩
  · have hc' : ¬uint.Z c < uint.Z (W32 14) := by word
    rw [decide_eq_false hc']
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) [_]
    isplitr
    · ipureintro; rfl
    iintro %sla ⟨Hsla, -⟩
    (try wp_auto)
    wp_apply (wp_Sprintf go!"unknown error code 0x%x"
        [.lit go!"unknown error code 0x", .dir none _root_.Perennial.fmt.verb_x] _ [_]
        [.int (uint.Z c)] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsla] as %msg ⟨-, -, %Hout⟩
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · unfold _root_.Perennial.fmt.isArg
        ipureintro; exact _root_.Perennial.fmt.IntArg.uint32 c
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    (try wp_auto)
    iapply HΦ
    ipureintro
    exact Or.inr ⟨by word, Hout⟩

end proof

end EtcdGrove
end Perennial
