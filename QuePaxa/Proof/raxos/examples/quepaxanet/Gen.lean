/-
The workload's inputs (`quepaxanet.go`): `mix`, `Gen(c, j)` (an input the store takes, `qInOk`: an
8-byte key `"key0000" ++ digit`, a put's value `"v" ++ digits c ++ "-" ++ digits j`, nonempty, not
`"nil"`, at most 42 bytes, ASCII) and `Gens(nc)`, remote's generator: the closure takes client `c`'s
counter, at index `c mod nc`, under a `sync.Mutex` (lock invariant: the `next` slice, `nc`
counters).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Digits
public import QuePaxa.Proof.raxos.examples.quepaxanet.Model
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

open raxos raxos.pure

/-! ## The inputs as Go values -/

instance QIn.countable : Pos.Countable QIn :=
  .ofInjective (fun x : QIn => Pos.Countable.encode x.1)
    (fun _ _ h => Subtype.ext (Pos.encode_inj h))

/-- `QIn`'s `BEq` is its decidable equality's (the instance linkv's pending lists erase with). -/
@[reducible] instance (priority := high) QIn.beq : BEq QIn := instBEqOfDecidableEq

/-- An input as the driver's boxed `In`. -/
abbrev qiv [GooseExts] [GoGlobalContext] (i : QIn) : GoInterface := inV (In.mk i.1.put i.1.k i.1.v)

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

/-- `mix(c, r)`: some number. -/
theorem mix.wp_proof (c r : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (App (Val (@! raxos.examples.quepaxanet.mix)) (Val #c)) (Val #r))
    {{ (x : w64), RET #x; True }} := by
  wp_start
  wp_auto
  wp_end

private theorem digStr_asc (n : w64) : asciiStr (opid.bstr (toString (uint.nat n))) := fun b hb => by
  have := opid.bstr_digits _ b hb; omega

/-- `Gen(c, j)`: an input the store takes (`qInOk`). -/
theorem Gen.wp_proof (c j : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (App (Val (@! raxos.examples.quepaxanet.Gen)) (Val #c)) (Val #j))
    {{ (x : In), RET #x; ⌜qInOk (kin x)⌝ }} := by
  wp_start
  wp_auto
  wp_apply mix.wp_proof as %x -
  wp_apply digit.wp_proof
  have hkey : (go!"key0000" ++ [W8 (uint.Z (W64 48 + x % W64 2 % W64 10))] : GoString).length
      = 8 := rfl
  have hkasc : asciiStr (go!"key0000" ++ [W8 (uint.Z (W64 48 + x % W64 2 % W64 10))] : GoString) := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · revert b hb; decide
    · word
  generalize (go!"key0000" ++ [W8 (uint.Z (W64 48 + x % W64 2 % W64 10))] : GoString) = K
    at hkey hkasc ⊢
  wp_if_destruct
  · wp_apply wp_digits
    wp_apply wp_digits
    have hlc := bstr_len_w64 c
    have hlj := bstr_len_w64 j
    have hCasc := digStr_asc c
    have hJasc := digStr_asc j
    generalize opid.bstr (toString (uint.nat c)) = C at hlc hCasc ⊢
    generalize opid.bstr (toString (uint.nat j)) = J at hlj hJasc ⊢
    iapply HΦ
    ipureintro
    refine ⟨⟨hkey, fun _ => ⟨by simp [kin], ?_⟩, ?_, hkasc, ?_⟩, ?_⟩
    · intro h
      have := congrArg List.head? h
      simp [kin] at this
    · simp [kin]; omega
    · intro b hb
      simp only [kin, List.mem_append, List.mem_singleton] at hb
      rcases hb with ((rfl | hb) | rfl) | hb
      · decide
      · exact hCasc b hb
      · decide
      · exact hJasc b hb
    · simp [kin]; omega
  · iapply HΦ
    ipureintro
    refine ⟨⟨hkey, fun h => by simp [kin] at h, by simp [kin], hkasc, by simp [kin, asciiStr]⟩, ?_⟩
    simp [kin]; omega

end gen

/-! ## `Gens` -/

section gens
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

/-- `Gens`' lock invariant: the counters, `nc` of them. -/
def gensInv (nc : w64) (sl : GoSlice) : IProp GF :=
  iprop(∃ l : List w64, sl ↦* l ∗ ⌜l.length = sint.nat nc⌝)

theorem gens_idx (nc id : w64) (hnc : 0 < sint.Z nc) (sl : GoSlice) (l : List w64)
    (Hl : l.length = sint.nat nc)
    (Hsll : l.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) :
    (0 ≤ sint.Z (id % nc) ∧ sint.Z (id % nc) < sint.Z sl.len) ∧
      (sint.Z (id % nc)).toNat < l.length ∧
      (0 ≤ sint.Z (id % nc) ∧ sint.Z (id % nc) < (l.length : Int)) := by
  have hpos : 0 < nc.toNat := by word
  have hu : (id % nc).toNat < nc.toNat := by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hpos
  have hm : 0 ≤ sint.Z (id % nc) ∧ sint.Z (id % nc) < sint.Z nc := by
    constructor <;> word
  obtain ⟨h1, h2⟩ := Hsll
  have h3 : ((sint.nat sl.len : Nat) : Int) = sint.Z sl.len := Int.toNat_of_nonneg h2
  have h4 : ((sint.nat nc : Nat) : Int) = sint.Z nc := Int.toNat_of_nonneg (Int.le_of_lt hnc)
  refine ⟨⟨hm.1, by omega⟩, by omega, hm.1, by omega⟩

/-- **`Gens(nc)`, `nc > 0`, meets remote's generator spec**: each call an input the store takes. -/
theorem Gens.wp_proof (nc : w64) (hnc : 0 < sint.Z nc) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.Gens)) (Val #nc))
    {{ (gen : GoFunc), RET #gen;
        EtcdGrove.lintest.genSpec (GF := GF) gen (fun x => iprop(∃ i : QIn, ⌜x = qiv i⌝)) }} := by
  wp_start as #Hpkg
  wp_auto
  wp_apply +noauto (wp_slice_make2 (V := w64) nc) as %sl ⟨Hsl, -⟩
  · ipureintro; word
  iapply fupd_wp
  imod sync.init_Mutex (gensInv nc sl) ⊤ mu_ptr $$ mu [Hsl] with #Hmu
  · inext
    unfold gensInv
    iexists _
    iframe Hsl
    ipureintro; simp
  imodintro
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  ipersist next
  ipersist nc
  wp_auto
  iapply HΦ
  unfold EtcdGrove.lintest.genSpec
  iintro %id
  iintro !> %Φ' %Hid HΦ'
  wp_pures
  wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  unfold gensInv
  icases HR with ⟨%l, Hsl, %Hl⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  obtain ⟨hb, hlt, hlt'⟩ := gens_idx nc id hnc sl l Hl Hsll
  have hnz : uint.Z nc ≠ 0 := by word
  simp only [hnz, ↓reduceIte]
  wp_auto
  simp only [hb.1, hb.2, _root_.and_self, ↓reduceIte]
  list_elem l (sint.Z (id % nc)).toNat as x
  wp_apply wp_load_slice_index sl (sint.Z (id % nc)) l _ x hb.1 $$ [Hsl] as Hsl
  · iframe Hsl; ipureintro; exact Hx_lookup
  wp_auto
  simp only [hb.1, hb.2, _root_.and_self, ↓reduceIte]
  wp_apply wp_store_slice_index sl (sint.Z (id % nc)) l (x + W64 1) $$ [Hsl] as Hsl
  · iframe Hsl; ipureintro; exact hlt'
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hsl]
  · iexists _
    iframe Hsl
    ipureintro; simp [Hl]
  wp_apply Gen.wp_proof as %g %Hg
  iapply HΦ'
  iintro !>
  ipureintro
  exact ⟨⟨kin g, Hg⟩, rfl⟩

end gens

end raxos.examples.quepaxanet
end Perennial
