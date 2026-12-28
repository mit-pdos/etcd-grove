/-
Lengths of what the redacting stringers build: `strings.Join` with a one-byte separator, and `fmt.Sprintf` of strings.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact
public import Perennial.Proof.fmt.OutLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

/-- Strings each at most as long as its bound, joined by a one-byte separator. -/
theorem length_intercalate_one (sep : GoString) (hs : sep.length = 1) :
    ∀ xs : List GoString, (sep.intercalate xs).length ≤ (xs.map (fun x => x.length + 1)).sum
  | [] => by simp
  | [x] => by simp
  | x :: y :: l => by
    have ih := length_intercalate_one sep hs (y :: l)
    simp only [List.intercalate, List.intersperse, List.flatten_cons, List.length_append, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- `ks` bounds the lengths of `xs`, one by one. -/
def lensLe (xs : List GoString) (ks : List Nat) : Prop := (xs.map (fun x => x.length + 1)).sum ≤ (ks.map (· + 1)).sum

theorem lensLe_nil : lensLe [] [] := by simp [lensLe]

theorem lensLe_snoc {xs : List GoString} {ks : List Nat} {j : Nat} {x : GoString} {c : Nat}
    (h : lensLe xs (ks.take j)) (hc : ks[j]? = some c) (hx : x.length ≤ c) : lensLe (xs ++ [x]) (ks.take (j + 1)) := by
  unfold lensLe at *
  rw [List.take_add_one, hc]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem lensLe_join {xs : List GoString} {ks : List Nat} {j : Nat} (h : lensLe xs (ks.take j)) (hj : ks.length ≤ j)
    (sep : GoString) (hs : sep.length = 1) : (sep.intercalate xs).length ≤ (ks.map (· + 1)).sum := by
  rw [List.take_of_length_le hj] at h
  exact Nat.le_trans (length_intercalate_one sep hs xs) h

section sprintf
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `Sprintf` of one string: the string between the two literals. -/
theorem Sprintf_str1 (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) (format p q : GoString)
    (he : format = _root_.Perennial.fmt.encode [.lit p, .dir none _root_.Perennial.fmt.verb_s, .lit q]) (hp : W8 37 ∉ p) (hq : W8 37 ∉ q)
    (sl : GoSlice) (dq : DFrac) (s : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} [interface.mkOk go.string #s] }}
      (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #format)) (Val #sl))
    {{ (r : GoString), RET #r; ⌜r.length = p.length + s.length + q.length⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply (_root_.Perennial.fmt.Sprintf_render_of wp_Sprintf _ _ sl _ [.str s] dq he ?fits ?nm ?nq) $$ [Hsl]
  case fits => exact .lit _ _ _ hp (.dir _ _ _ _ _ (.inl rfl) (.lit _ _ _ hq .nil))
  case nm => simp [_root_.Perennial.fmt.Arg.NoMethod]
  case nq => intro zw h; simp [_root_.Perennial.fmt.verb_s, _root_.Perennial.fmt.verb_q] at h
  · iframe
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .str s
    iapply BigSepL2.bigSepL2_nil.2
    itrivial
  inext
  iintro %r ⟨-, -, %Hr⟩
  iapply HΦ
  ipureintro
  subst Hr
  have hv : ¬ (_root_.Perennial.fmt.verb_s = _root_.Perennial.fmt.verb_x) := by decide
  simp [_root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn, hv]; omega

/-- `Sprintf` of three strings between four literals. -/
theorem Sprintf_str3 (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) (format p1 p2 p3 p4 : GoString)
    (he : format = _root_.Perennial.fmt.encode [.lit p1, .dir none _root_.Perennial.fmt.verb_s, .lit p2, .dir none _root_.Perennial.fmt.verb_s, .lit p3,
      .dir none _root_.Perennial.fmt.verb_s, .lit p4])
    (h1 : W8 37 ∉ p1) (h2 : W8 37 ∉ p2) (h3 : W8 37 ∉ p3) (h4 : W8 37 ∉ p4)
    (sl : GoSlice) (dq : DFrac) (s1 s2 s3 : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk go.string #s1, interface.mkOk go.string #s2, interface.mkOk go.string #s3] }}
      (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #format)) (Val #sl))
    {{ (r : GoString), RET #r;
        ⌜r.length = p1.length + s1.length + p2.length + s2.length + p3.length + s3.length + p4.length⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply (_root_.Perennial.fmt.Sprintf_render_of wp_Sprintf _ _ sl _ [.str s1, .str s2, .str s3] dq he ?fits ?nm ?nq) $$ [Hsl]
  case fits =>
    exact .lit _ _ _ h1 (.dir _ _ _ _ _ (.inl rfl) (.lit _ _ _ h2 (.dir _ _ _ _ _ (.inl rfl)
      (.lit _ _ _ h3 (.dir _ _ _ _ _ (.inl rfl) (.lit _ _ _ h4 .nil))))))
  case nm => simp [_root_.Perennial.fmt.Arg.NoMethod]
  case nq => intro zw h; simp [_root_.Perennial.fmt.verb_s, _root_.Perennial.fmt.verb_q] at h
  · iframe
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .str s1
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .str s2
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .str s3
    iapply BigSepL2.bigSepL2_nil.2
    itrivial
  inext
  iintro %r ⟨-, -, %Hr⟩
  iapply HΦ
  ipureintro
  subst Hr
  have hv : ¬ (_root_.Perennial.fmt.verb_s = _root_.Perennial.fmt.verb_x) := by decide
  simp [_root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn, hv]; omega

end sprintf

section stringer
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `NewLoggableTxnRequest(r)` allocates the stringer. -/
theorem newTxnStringer (r : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb }}
      (App (Val (@! etcdserverpb.NewLoggableTxnRequest)) (Val #r))
    {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p);
        p ↦□ etcdserverpb.txnRequestStringer.mk r }} := by
  wp_start as -
  wp_auto
  wp_alloc p as Hp
  ipersist Hp
  wp_auto
  iapply HΦ $$ Hp

end stringer

end EtcdGrove
end Perennial
