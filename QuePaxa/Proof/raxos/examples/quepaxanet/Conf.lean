/-
The configuration's functions (`quepaxanet.go`): the Go value of a configuration (`goConf`),
`choose(ns)` (a configuration of `ns` replicas, any valid one: `rand.Intn` is arbitrary), `encode`
(`encConf`), `decode(b, ns)` (its inverse on a valid configuration of `ns` replicas), `String` (the
log's text), `attemptMs`/`attempt` (some duration), and `log.Println` of a string (Perennial's model
of `log.Println` does nothing).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Digits
public import QuePaxa.Proof.raxos.Pure.Conf
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.log.Base
public import Proof.math.rand.IntnPos

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

open raxos raxos.pure

/-- A configuration's Go value (`Conf`). -/
def goConf [GooseExts] (c : QConf) : raxos.examples.quepaxanet.Conf :=
  ⟨W64 c.n, W64 c.se, W64 c.pipe, W64 c.ep, W64 c.tmo⟩

instance Conf.countable [GooseExts] : Pos.Countable raxos.examples.quepaxanet.Conf :=
  .ofInjective (fun v => Pos.Countable.encode (v.N', v.ServerMode', v.Pipeline', v.Epoch',
    v.TimeoutUs'))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)

theorem w8_small (x : Nat) (hx : x < 256) : uint.Z (W8 (x : Int)) = x := by
  simp only [uint.Z, W8, BitVec.toNat_ofInt]
  omega

theorem uZ1 : uint.Z (W64 1) = 1 := rfl
theorem uZ5 : uint.Z (W64 5) = 5 := rfl
theorem uZ5000 : uint.Z (W64 5000) = 5000 := rfl
theorem uZ40000 : uint.Z (W64 40000) = 40000 := rfl

open scoped encoding.binary

set_option hygiene false in
/-- `decode`'s checks of a valid configuration: each `if` takes its true branch. -/
local macro "dec_rest" : tactic => `(tactic|
  (repeat (wp_if_destruct <;> (try (exfalso; first | exact Hif rfl | (revert Hif; simp (disch := omega) only [hz, uZ1, uZ5, uZ5000, uZ40000]; omega))))))

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

/-- `attemptMs(nc)`: some number. -/
theorem attemptMs.wp_proof (nc : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.attemptMs)) (Val #nc))
    {{ (d : w64), RET #d; True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `attempt(nc)`: some duration. -/
theorem attempt.wp_proof (nc : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.attempt)) (Val #nc))
    {{ (d : w64), RET #d; True }} := by
  wp_start
  wp_auto
  wp_apply attemptMs.wp_proof as %m -
  iapply HΦ
  itrivial

/-- `choose(ns)`, `1 ≤ ns ≤ 255`: a configuration of `ns` replicas (`okFor ns`; `rand.Intn` is
arbitrary). -/
theorem choose.wp_proof (ns : Nat) (h1 : 1 ≤ ns) (h2 : ns ≤ 255) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.choose)) (Val #(W64 ns)))
    {{ (c : QConf), RET #(goConf c); ⌜c.okFor ns⌝ }} := by
  wp_start
  ihave #Hr : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_auto
  wp_apply _root_.Perennial.math.rand.wp_Intn_pos (GF := GF) (W64 2) (by decide) $$ [$Hr] as %x2 %Hx2
  wp_apply _root_.Perennial.math.rand.wp_Intn_pos (GF := GF) (W64 5) (by decide) $$ [$Hr] as %x3 %Hx3
  wp_apply _root_.Perennial.math.rand.wp_Intn_pos (GF := GF) (W64 5) (by decide) $$ [$Hr] as %x4 %Hx4
  wp_apply _root_.Perennial.math.rand.wp_Intn_pos (GF := GF) (W64 8) (by decide) $$ [$Hr] as %x5 %Hx5
  have key : ∃ c : QConf, c.okFor ns ∧
      goConf c = ⟨W64 ns, x2, W64 1 + x3, W64 1 + x4, W64 5000 + W64 5000 * x5⟩ := by
    refine ⟨⟨ns, uint.nat x2, 1 + uint.nat x3, 1 + uint.nat x4, 5000 + 5000 * uint.nat x5⟩, ?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      unfold QConf.valid; simp only
      refine ⟨h1, h2, by word, by omega, by word, by omega, by word, by omega, by word, by omega⟩
    · unfold goConf; simp only
      congr 1 <;> word
  obtain ⟨c, hc, hcv⟩ := key
  rw [← hcv]
  iapply HΦ; ipureintro; exact hc

/-- `c.encode()`: the configuration's five bytes. -/
theorem Conf.encode.wp_proof (cp : Loc) (c : QConf) (hc : c.valid) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ cp ↦ goConf c }}
      (App (Val (cp @!! go.GoType.PointerType raxos.examples.quepaxanet.Conf.ty @!! go!"encode"))
        (Val #()))
    {{ (b : GoSlice), RET #b; cp ↦ goConf c ∗ b ↦* encConf c }} := by
  wp_start as Hc
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 (uint.Z (W64 c.n)), W8 (uint.Z (W64 c.se)),
    W8 (uint.Z (W64 c.pipe)), W8 (uint.Z (W64 c.ep)), W8 (uint.Z (W64 c.tmo / W64 5000))]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  have he : ([W8 (uint.Z (W64 c.n)), W8 (uint.Z (W64 c.se)),
    W8 (uint.Z (W64 c.pipe)), W8 (uint.Z (W64 c.ep)), W8 (uint.Z (W64 c.tmo / W64 5000))] : List w8)
      = encConf c := by
    obtain ⟨hn1, hn, hse, hp1, hp2, he1, he2, ht1, ht2, -⟩ := hc
    unfold encConf
    simp only [List.cons.injEq, and_true]
    refine ⟨by word, by word, by word, by word, ?_⟩
    have : W64 c.tmo / W64 5000 = W64 (c.tmo / 5000 : Nat) := by word
    rw [this]; word
  rw [he]
  iapply HΦ; iframe

/-- `c.String()`: some string. -/
theorem Conf.String.wp_proof (cp : Loc) (c : QConf) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ cp ↦ goConf c }}
      (App (Val (cp @!! go.GoType.PointerType raxos.examples.quepaxanet.Conf.ty @!! go!"String"))
        (Val #()))
    {{ (s : GoString), RET #s; cp ↦ goConf c }} := by
  wp_start as Hc
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_digits
  wp_apply wp_digits
  wp_apply wp_digits
  wp_apply wp_digits
  wp_apply wp_digits
  iapply HΦ; iframe

/-- `decode(b, N)` on a valid configuration's five bytes, `N` its number of replicas: the
configuration, accepted. -/
theorem decode.wp_proof (c : QConf) (hc : c.valid) (b : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ b ↦* encConf c }}
      (App (App (Val (@! raxos.examples.quepaxanet.decode)) (Val #b)) (Val #(W64 c.n)))
    {{ RET (PairV #(goConf c) #true); b ↦* encConf c }} := by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  unfold encConf at Hlen ⊢
  simp only [List.length_cons, List.length_nil] at Hlen
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ (W8 c.n) (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ _ (W8 c.se) (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ _ (W8 c.pipe) (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ _ (W8 c.ep) (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ _ (W8 (c.tmo / 5000)) (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  obtain ⟨hn1, hn, hse, hp1, hp2, he1, he2, ht1, ht2, ht3⟩ := hc
  have hb : ∀ x : Nat, x < 256 → W64 (uint.Z (W8 (x : Int))) = W64 (x : Int) := fun x hx => by
    rw [w8_small x hx]
  have htm : W64 5000 * W64 (uint.Z (W8 ((c.tmo : Int) / 5000))) = W64 (c.tmo : Int) := by
    have ht : ((c.tmo : Int) / 5000) = ((c.tmo / 5000 : Nat) : Int) := by omega
    rw [ht, w8_small _ (by omega)]
    have : c.tmo = 5000 * (c.tmo / 5000) := by omega
    conv => rhs; rw [this]
    word
  rw [hb c.n (by omega), hb c.se (by omega), hb c.pipe (by omega), hb c.ep (by omega), htm]
  have hz : ∀ x : Nat, x < 2 ^ 64 → uint.Z (W64 (x : Int)) = x := fun x hx => by
    simp only [uint.Z, W64, BitVec.toNat_ofInt]; omega
  dec_rest
  unfold goConf at *; iapply HΦ $$ Hb

/-- `log.Println(s)` of a string (Perennial's model of `log.Println` does nothing; Go formats a
string operand without calling any method). -/
theorem wp_log_Println [log.Assumptions] (s : GoString) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ sl ↦* [interface.mkOk go.string #s] }}
      (App (Val (@! Perennial.log.Println)) (Val #sl))
    {{ RET #(); True }} := by
  wp_start as -
  wp_end

end wps

end raxos.examples.quepaxanet
end Perennial
