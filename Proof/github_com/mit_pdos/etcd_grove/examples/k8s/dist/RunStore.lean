/-
Lean-first (no Rocq counterpart).

`RunStore`'s proof (`Spec/.../k8s/dist/RunStore.lean`; k8s-dist K8-35): the seeds through a client of `eps`
(`SeedShared`), the API servers' wait, the cache and lintest's clients (`RunLin2.specChk` with `AcceptAll`'s
model as the checker's, the store's semantic model `pMF g0 decOp` as the clients'), then the checks.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CheckShared
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitAccept
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__NewCache
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Record
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.PastRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.PinnedRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.AcceptAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.HistoryRevs
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.FailureFree
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__NoForeign
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__RealCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2Chk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ListBound
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s client etcd_dist k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

instance storeDoOk_persistent (c : StoreCfg GF DObj) (g0 : HSt) (libState : linkv.PSet HSt Input → IProp GF)
    (E : CoPset) (addrsL : List GoString) (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec) :
    Persistent (storeDoOk c g0 libState E addrsL cd) := by
  unfold storeDoOk; infer_instance

/-- `clientCoreAt_of_new` (`etcd/dist/client/LeaseDefs.lean`) without its `v3rpc.Assumptions`, which its
proof does not use and `RunStore.spec` does not take. -/
theorem clientCoreAt_of_new' (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ∗ clientNoProxy cl ⊢ clientCoreAt cl := by
  iintro ⟨#Hnc, #Hnp⟩
  iunfold isNewClient at Hnc
  icases Hnc with ⟨#Hkv, #Hrc, -⟩
  iunfold clientKVAt at Hkv
  icases Hkv with ⟨%Hnn, %conn, %sl, #Hconn, -, #Hco, -⟩
  iunfold retryClientOk at Hrc
  icases Hrc with ⟨-, #Hlg, -⟩
  iunfold clientNoProxy at Hnp
  icases Hnp with ⟨%cfg, %n, -, #Hcfg, -⟩
  iunfold clientCoreAt
  iframe Hlg
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists conn; iexact Hconn
  isplitr
  · iexists sl; iexact Hco
  iexists cfg; iexact Hcfg

/-- The clock's invariant (`CounterClock`), apart from lintest's. -/
abbrev k8sdistClockN : Namespace := nroot.@"k8sdistClock"

theorem lintestN_k8sdistClockN : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ ↑k8sdistClockN :=
  mask_ndot_ne' nroot "lintest" "k8sdistClock" (by decide)

/-- The invariants holding `RunStore`'s three counters (`past`, `pinned`, `rawLost`): the two counters' plain
ownership, their values unused by the proof, and `rawLost`'s ghost tracker (`rawLostInv`). -/
abbrev k8sdistAtomN : Namespace := nroot.@"k8sdistAtom"

/-- A zero `atomic.Int64` is owned at `0` (as `mvccfull`'s `ownInt64_of_zero`). -/
theorem ownInt64_zero (l : Loc) :
    (l ↦ (zeroValDef : sync.atomic.Int64) : IProp GF) ⊢ sync.atomic.ownInt64 l (DFrac.own 1) (W64 0) := by
  rw [sync.atomic.ownInt64_unseal]
  unfold sync.atomic.ownInt64Def
  rw [show ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : sync.atomic.Int64) =
    zeroValDef from rfl]

/-- A zero `atomic.Bool` is owned at `false`. -/
theorem ownBool_zero (l : Loc) :
    (l ↦ (zeroValDef : sync.atomic.Bool') : IProp GF) ⊢ sync.atomic.ownBool l (DFrac.own 1) false := by
  rw [sync.atomic.ownBool_unseal]
  unfold sync.atomic.ownBoolDef
  rw [show ({ «_#0'» := zero_val _, v' := sync.atomic.b32w false } : sync.atomic.Bool') = zeroValDef from rfl]

/-- `atomic.Int64.Add` on a counter kept in an invariant. -/
theorem wp_Int64_Add_inv (N : Namespace) (u : Loc) (d : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv N (∃ v, sync.atomic.ownInt64 (GF := GF) u (DFrac.own 1) v) }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Int64.ty @!! go!"Add")) (Val #d))
    {{ (v : w64), RET #v; True }} := by
  iintro %Φ ⟨#Hp, #Hi⟩ HΦ
  wp_apply_core sync.atomic.Int64.wp_Add u d $$ [] [HΦ]
  · iexact Hp
  iinv Hi with ⟨%av, >Ha⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑N from Std.LawfulSet.empty_subset)
  iintro Hcl3
  inext
  iexists av
  iframe
  iintro Ha
  imod Hcl3 with -
  imod Hclose $$ [Ha] with -
  · inext; iexists _; iframe
  imodintro
  iapply HΦ; ipureintro; trivial

/-- `atomic.Int64.Load` of a counter kept in an invariant. -/
theorem wp_Int64_Load_inv (N : Namespace) (u : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv N (∃ v, sync.atomic.ownInt64 (GF := GF) u (DFrac.own 1) v) }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Int64.ty @!! go!"Load")) (Val #()))
    {{ (v : w64), RET #v; True }} := by
  iintro %Φ ⟨#Hp, #Hi⟩ HΦ
  wp_apply_core sync.atomic.Int64.wp_Load u (DFrac.own 1) $$ [] [HΦ]
  · iexact Hp
  iinv Hi with ⟨%av, >Ha⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑N from Std.LawfulSet.empty_subset)
  iintro Hcl3
  inext
  iexists av
  iframe
  iintro Ha
  imod Hcl3 with -
  imod Hclose $$ [Ha] with -
  · inext; iexists _; iframe
  imodintro
  iapply HΦ; ipureintro; trivial

/-- (K10-6, C1) **A witness that `rawLost` was set**: some answer's `Raw` did not cross the wire (`RawOK = false`).
Persistent; `rawLostInv` refutes it while the flag is `false`. -/
def rawSet (γr : GName) : IProp GF := ghostMapElem γr (0 : Nat) DFrac.discard (0 : Nat)

instance rawSet_persistent (γr : GName) : Persistent (rawSet (GF := GF) γr) := by
  unfold rawSet; infer_instance

instance rawSet_timeless (γr : GName) : Timeless (rawSet (GF := GF) γr) := by
  unfold rawSet; infer_instance

/-- (K10-6, C1) **`rawLost`'s invariant**: the flag, and a ghost map that is empty while the flag is `false`; once it
is not, it keeps a witness, so a later `Store(true)` hands one out again. -/
def rawLostInv (γr : GName) (u : Loc) : IProp GF :=
  iprop(∃ (v : Bool) (M : GMap Nat Nat), sync.atomic.ownBool u (DFrac.own 1) v ∗ ghostMapAuth γr 1 M ∗
    ⌜v = false → M = ∅⌝ ∗ (⌜M = ∅⌝ ∨ rawSet γr))

theorem rawSet_mint (γr : GName) (M : GMap Nat Nat) :
    (ghostMapAuth γr 1 M ∗ (⌜M = ∅⌝ ∨ rawSet γr) : IProp GF) ⊢
      |==> ∃ M' : GMap Nat Nat, ghostMapAuth γr 1 M' ∗ rawSet γr := by
  iintro ⟨Hm, Hw⟩
  icases Hw with (%HM | #Hr)
  · subst HM
    imod ghost_map_insert_persist (GF := GF) (γ := γr) (0 : Nat) (0 : Nat) (by rfl) $$ Hm with ⟨Hm, #Hr⟩
    imodintro
    iexists _
    iframe Hm
    iunfold rawSet
    iexact Hr
  · imodintro
    iexists M
    iframe Hm Hr

theorem rawSet_refute (γr : GName) :
    (ghostMapAuth γr 1 (∅ : GMap Nat Nat) ∗ rawSet γr : IProp GF) ⊢ False := by
  iintro ⟨Hm, Hr⟩
  iunfold rawSet at Hr
  ihave %H := ghost_map_lookup (GF := GF) $$ Hm Hr
  exact absurd H (by simp)

/-- (K10-6) `atomic.Bool.Store(true)` to `rawLost`: gives the witness. -/
theorem wp_Bool_Store_raw (N : Namespace) (γr : GName) (u : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv N (rawLostInv γr u) }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Store")) (Val #true))
    {{ RET #(); rawSet γr }} := by
  iintro %Φ ⟨#Hp, #Hi⟩ HΦ
  wp_apply_core sync.atomic.Bool.wp_Store u true $$ [] [HΦ]
  · iexact Hp
  iinv Hi with HI Hclose
  iunfold rawLostInv at HI
  icases HI with ⟨%av, %M, >Ha, >Hm, >%Hv, >Hw⟩
  imod rawSet_mint γr M $$ [Hm Hw] with ⟨%M', Hm, #Hr⟩
  · iframe Hm Hw
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑N from Std.LawfulSet.empty_subset)
  iintro Hcl3
  inext
  iexists av
  iframe Ha
  iintro Ha
  imod Hcl3 with -
  imod Hclose $$ [Ha Hm] with -
  · inext; iunfold rawLostInv; iexists true, M'; iframe Ha Hm; isplitr
    · ipureintro; intro h; cases h
    · iright; iexact Hr
  imodintro
  iapply HΦ; iexact Hr

/-- (K10-6) `atomic.Bool.Load` of `rawLost`: `false` refutes every witness held at the `Load`
(here, those of a history's `opsIoOk`). -/
theorem wp_Bool_Load_raw (N : Namespace) (γr : GName) (u : Loc) (R : IProp GF) [Persistent R] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv N (rawLostInv γr u) ∗ (R ∨ rawSet γr) }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Load")) (Val #()))
    {{ (v : Bool), RET #v; ⌜v = false⌝ -∗ R }} := by
  iintro %Φ ⟨#Hp, #Hi, #HR⟩ HΦ
  wp_apply_core sync.atomic.Bool.wp_Load u (DFrac.own 1) $$ [] [HΦ]
  · iexact Hp
  iinv Hi with HI Hclose
  iunfold rawLostInv at HI
  icases HI with ⟨%av, %M, >Ha, >Hm, >%Hv, >Hw⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑N from Std.LawfulSet.empty_subset)
  iintro Hcl3
  inext
  iexists av
  iframe Ha
  iintro Ha
  imod Hcl3 with -
  cases av
  · have hM := Hv rfl
    subst hM
    icases HR with (#HR | #Hr)
    · imod Hclose $$ [Ha Hm Hw] with -
      · inext; iunfold rawLostInv; iexists false, ∅; iframe Ha Hm Hw; ipureintro; intro; rfl
      imodintro
      iapply HΦ; iintro -; iexact HR
    · iexfalso
      iapply rawSet_refute γr $$ [Hm]
      iframe Hm Hr
  · imod Hclose $$ [Ha Hm Hw] with -
    · inext; iunfold rawLostInv; iexists true, M; iframe Ha Hm Hw; ipureintro; exact Hv
    imodintro
    iapply HΦ; iintro %h; cases h

/-- `AcceptAll`'s model allows every history (`RunLin2.specChk`'s first premise). -/
theorem acceptS_lin {σ : Type} (M : github_com.anishathalye.porcupine.Theory.SeqModel σ github_com.anishathalye.porcupine.OpV)
    (h : List (github_com.anishathalye.porcupine.Theory.Op github_com.anishathalye.porcupine.OpV)) :
    github_com.anishathalye.porcupine.Theory.Linearizable M h →
      github_com.anishathalye.porcupine.Theory.Linearizable (acceptS (GF := GF)).M h := by
  rintro ⟨π, hnd, hmem, -, hpw⟩
  refine ⟨π, hnd, hmem, ?_, hpw⟩
  generalize github_com.anishathalye.porcupine.Theory.vals h π = l
  show (github_com.anishathalye.porcupine.Theory.run acceptM () l).isSome
  induction l with
  | nil => rfl
  | cons a t ih => exact ih

/-- (K10-6) The plain part of `k8setcd3S g0`'s `ioOk`, which `distS` keeps for every answer. -/
def distPlain (g0 : HSt) (i o : GoInterface) : IProp GF :=
  iprop(∃ x y, ⌜i = boxIn x ∧ o = boxOut y ∧
    (x.Kind' = W64 5 → y.Err' ≠ W64 4 ∧ ∀ n, parseRVD x.MinRV' = some n → uint.Z n < 2 ^ 63) ∧
    GenInA x ∧ FloorOk g0.st.rv x⌝)

instance distPlain_persistent (g0 : HSt) (i o : GoInterface) : Persistent (distPlain (GF := GF) g0 i o) := by
  unfold distPlain; infer_instance

theorem distPlain_of (g0 : HSt) (i o : GoInterface) :
    (k8setcd3S (GF := GF) g0).ioOk i o ⊢ distPlain g0 i o := by
  dsimp only [k8setcd3S, distPlain]
  iintro ⟨%x, %y, %h, -, -⟩
  iexists x, y
  ipureintro
  exact h

/-- **The clients' model spec of `RunStore`** (K8-43): the store's model with foreign revisions (`pMF g0 decOp`,
`storeDoOk`'s), its answers' `ioOk` at `k8setcd3S g0`: its plain part always, its whole unless `rawLost`'s
tracker `γr` holds a witness (`rawSet`, K10-6: `RealCheck` runs only when no answer lost its `Raw`), and what `HistoryRevs` and `CheckShared` need of each
operation: `RevsBelow`, `Gen`'s short `PreRV`, and at most 200 events in an unfailed watch's answer. -/
def distS (g0 : HSt) (γr : GName) : github_com.anishathalye.porcupine.ModelSpec GF (linkv.PSet HSt Input) where
  M := pMF g0 decOp
  rep := (k8setcd3S (GF := GF) g0).rep
  ioOk i o := iprop(distPlain g0 i o ∗ ((k8setcd3S (GF := GF) g0).ioOk i o ∨ rawSet γr) ∗ ⌜∃ x y, i = boxIn x ∧ o = boxOut y ∧ RevsBelow x y ∧
    x.PreRV'.length ≤ 8 ∧ (x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200) ∧
    RecBelow (2 ^ 62) x y⌝)
  ioOk_pers _ _ := by infer_instance

/-- What `gen` gives `apply` (K8-43): an input `Gen` made for a client `< n`, with `storeDoOk`'s premises and
`Gen`'s revision facts. -/
def inOkD (c : StoreCfg GF DObj) (g0 : HSt) (n : Nat) (i : GoInterface) : IProp GF :=
  iprop(∃ x : Input, ⌜i = boxIn x ∧ GenInA x ∧ FloorOk g0.st.rv x ∧ 0 ≤ sint.Z x.Client' ∧ sint.nat x.Client' < n ∧
    (∀ y, InRevsBelow (2 ^ 62) x y) ∧ x.PreRV'.length ≤ 8 ∧
    (x.UseCached' = true → uint.nat x.Cached'.ResourceVersion' < 2 ^ 62)⌝ ∗ cachedIn c x)

/-- (K8-45) What `distS`'s `ioOk` gives of an operation, besides its boxing: `RevsBelow`, `Gen`'s short `PreRV`,
at most 200 events in an unfailed watch's answer, and (from `k8setcd3S`'s `ioOk`) `GenInA`. -/
def DistOpOk (x : Input) (y : Output) : Prop :=
  RevsBelow x y ∧ x.PreRV'.length ≤ 8 ∧
    (x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200) ∧ GenInA x ∧
    RecBelow (2 ^ 62) x y

theorem distS_opsIoOk_pure (g0 : HSt) (γr : GName) (lops : List github_com.anishathalye.porcupine.Operation) :
    github_com.anishathalye.porcupine.opsIoOk (distS (GF := GF) g0 γr) lops ⊢
      ⌜∀ o ∈ lops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ DistOpOk x y⌝ := by
  unfold github_com.anishathalye.porcupine.opsIoOk
  refine (BigSepL.bigSepL_mono (Ψ := fun _ o =>
    iprop(⌜∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ DistOpOk x y⌝ : IProp GF)) ?_).trans
    (BigSepL.bigSepL_pure_intro.trans (pure_mono fun h o ho => ?_))
  · intro k o _
    dsimp only [distS, distPlain]
    iintro ⟨⟨%x, %y, %h1⟩, -, %h2⟩
    ipureintro
    obtain ⟨x', y', hi, ho, hr, hp, hw, hrc⟩ := h2
    obtain ⟨hi1, -, -, hga, -⟩ := h1
    have hx : x = x' := Input_intoVal_inj (sem := sem) (package_sem := package_sem)
      (GoInterfaceOk.mk.inj (GoInterface.ok.inj (hi1.symm.trans hi))).2
    subst hx
    exact ⟨x, y', hi, ho, hr, hp, hw, hga, hrc⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
    exact h k _ (List.getElem?_eq_getElem hk)

/-- (K10-6) A history's `distS` facts give its `k8setcd3S` ones, unless some answer lost its `Raw`. -/
theorem distS_opsIoOk_k8s (g0 : HSt) (γr : GName) (lops : List github_com.anishathalye.porcupine.Operation) :
    github_com.anishathalye.porcupine.opsIoOk (distS (GF := GF) g0 γr) lops ⊢
      github_com.anishathalye.porcupine.opsIoOk (k8setcd3S (GF := GF) g0) lops ∨ rawSet γr := by
  unfold github_com.anishathalye.porcupine.opsIoOk
  induction lops with
  | nil =>
    exact BigSepL.bigSepL_nil_intro.trans BI.or_intro_l
  | cons o t ih =>
    refine BigSepL.bigSepL_cons.1.trans ?_
    iintro ⟨Ho, Ht⟩
    ihave Ht := ih $$ Ht
    dsimp only [distS]
    icases Ho with ⟨-, Ho, -⟩
    icases Ho with (Ho | #Hr)
    · icases Ht with (Ht | #Hr)
      · ileft; iapply BigSepL.bigSepL_cons.2; iframe Ho Ht
      · iright; iexact Hr
    · iright; iexact Hr

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ b ∈ l2, ∃ a ∈ l1, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem exists_boxed_xs (lops : List github_com.anishathalye.porcupine.Operation) (P : Input → Output → Prop)
    (h : ∀ o ∈ lops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ P x y) :
    ∃ xs : List (Input × Output),
      List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) lops xs ∧ ∀ p ∈ xs, P p.1 p.2 := by
  induction lops with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons o t ih =>
    obtain ⟨x, y, h1, h2, hp⟩ := h o List.mem_cons_self
    obtain ⟨xs, hf, hx⟩ := ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨(x, y) :: xs, .cons ⟨h1, h2⟩ hf, fun p hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact hx p hq

include hG sem package_sem in
/-- A history of boxed generated inputs writes workload keys, with fields that fit (`lin_hist_lists`'
premises). -/
theorem opsInFit_of_boxed (lops : List github_com.anishathalye.porcupine.Operation)
    (h : ∀ o ∈ lops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ GenInA x) :
    OpsIn wkKeysL (github_com.anishathalye.porcupine.histOf lops) ∧
      OpsFit (github_com.anishathalye.porcupine.histOf lops) := by
  have key : ∀ op ∈ github_com.anishathalye.porcupine.histOf lops, ∀ x a,
      decOp op.val = some (x, a) → GenInA x := by
    intro op hop x a hd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hop
    obtain ⟨x', y', h1, h2, hg⟩ := h o ho
    simp only [github_com.anishathalye.porcupine.opOf, h1, h2] at hd
    rw [k8s_etcd3.decOp_box (hG := hG)] at hd
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hd)
    exact hg
  exact ⟨fun op hop x a hd => writeIn_of_genInA (key op hop x a hd),
    fun op hop x a hd => writeFit_of_genInA (key op hop x a hd)⟩

theorem RunStore.wp_proof
    (wp_SetFeatures : SetFeatures.spec (GF := GF) (hG := hG))
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_SeedShared : SeedShared.spec (GF := GF) (hG := hG))
    (wp_AwaitAccept : etcd_dist_client.AwaitAccept.spec (GF := GF) (hG := hG))
    (wp_NewCache : Seeded.NewCache.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Record : Record.spec (GF := GF) (hG := hG))
    (wp_PastRead : PastRead.spec (GF := GF) (hG := hG))
    (wp_PinnedRead : PinnedRead.spec (GF := GF) (hG := hG))
    (wp_AcceptAll : AcceptAll.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_Run : lintest.RunLin2.specChk (GF := GF) (hG := hG))
    (wp_HistoryRevs : HistoryRevs.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_itoa : itoa.spec (GF := GF) (hG := hG))
    (wp_CheckShared : CheckShared.spec (GF := GF) (hG := hG))
    (wp_FailureFree : FailureFree.spec (GF := GF) (hG := hG))
    (wp_NoForeign : Seeded.NoForeign.spec (GF := GF) (hG := hG))
    (wp_RealCheck : Seeded.RealCheck.spec (GF := GF) (hG := hG)) :
    RunStore.spec (GF := GF) (hG := hG) := by
  intro _ _ w eps addrs epsL addrsL obs Γ c Q E hAs hV hauth htb hrb hpl hE hC hW hO hWO h31 hlen h60
  wp_start as ⟨Hcc, Hlt, #Heps, #Haddrs, #Hms, #Hap, Hseeds, Hcontract, Hobs⟩
  ihave #P3 : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pdc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client $$ []
  · iPkgInit
  ihave #Plt : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_SetFeatures as %bf -
  (try wp_auto)
  cases bf
  · wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  wp_auto
  wp_apply wp_NewNop as %lg Hlg
  wp_apply (wp_NewClients eps epsL lg (Classical.choice hV) htb hpl) $$ [$Hlt $Hlg] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new' cl epsL (Classical.choice hV) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkvc⟩ := kvClient_of_new cl epsL (Classical.choice hV) Γ $$ [Hnc Hnp Hms]
  · iframe #
  wp_auto
  wp_apply (wp_SeedShared cl api epsL (Classical.choice hV) Γ Q hAs hauth) $$ [$Hlt $Hseeds] as %sd %ok ⟨Hlt, Hsd⟩
  · iframe #
  (try wp_auto)
  wp_apply wp_Close as %ce -
  · iframe #
  (try wp_auto)
  icases Hsd with (%Hok | ⟨%Hok, %r1, %r2, %σ1, %σ2, HQ1, HQ2, %Hr, #Hst0, %hs, Hh0, Hhs⟩)
  · subst Hok
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hok
  wp_auto
  wp_apply wp_AwaitAccept addrs addrsL as %up -
  · iframe #
  (try wp_auto)
  cases up
  · wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  obtain ⟨hr1, hr2, hr1g, hr12, -⟩ := Hr
  have hpre : uint.nat r1 = σ1.rev + 1 ∧ uint.nat r2 = σ2.rev + 1 ∧ 1 < uint.nat r1 ∧ uint.nat r1 < uint.nat r2 :=
    ⟨hr1, hr2, hr1g, hr12⟩
  imod Hcontract $$ %r1 %r2 %σ1 %σ2 HQ1 HQ2 %hpre with ⟨%Hrb, %libState, Hlib, #Hcodec⟩
  obtain ⟨Hwf, -, Hg0rv, -⟩ := seedSharedL_ok r1 r2 hr1g hr12
  ihave %Hs0rv : ⌜sd.st0'.rv' = (seedSharedL r1 r2).st.rv⌝ $$ [Hst0]
  · iunfold storeOwn at Hst0; icases Hst0 with ⟨-, %h⟩; ipureintro; exact h
  have hf62 : uint.Z sd.st0'.rv' < 2 ^ 62 := by
    rw [Hs0rv, Hg0rv]; have : uint.nat r2 < 2 ^ 61 := Hrb; word
  iunfold storeObsOk at Hobs
  icases Hobs with ⟨#Hready, Hhist⟩
  wp_auto
  wp_bind (App (Val _) (Val _))
  iapply Hready
  · ipureintro; trivial
  inext
  iintro -
  wp_auto
  wp_method_call
  (try wp_auto)
  wp_apply wp_NewCache c storeRevBound sd w.Clients' w.Ops' hf62 as %tbl ⟨#Htbl, #Hfl⟩
  (try wp_auto)
  wp_bind (App (Val _) (Val _))
  iapply Hcodec
  · ipureintro; trivial
  inext
  iintro %cd #Hdo
  wp_auto
  wp_apply wp_AcceptAll as %m ⟨%Hp, #Hinit, %Hsc, #Hstep, #Heh⟩
  wp_apply wp_CounterClock k8sdistClockN hrb as %clk ⟨%clockVal, #Hclk, Ht0⟩
  (try wp_auto)
  ipersist tbl
  ipersist codec
  ipersist addrs
  ihave Hpast := ownInt64_zero past_ptr $$ past
  ihave Hpinned := ownInt64_zero pinned_ptr $$ pinned
  ihave HrawLost := ownBool_zero rawLost_ptr $$ rawLost
  imod inv_alloc (k8sdistAtomN.@"past") ⊤ (∃ v, sync.atomic.ownInt64 (GF := GF) past_ptr (DFrac.own 1) v)
    $$ [Hpast] with #Ipast
  · inext; iexists _; iexact Hpast
  imod inv_alloc (k8sdistAtomN.@"pinned") ⊤ (∃ v, sync.atomic.ownInt64 (GF := GF) pinned_ptr (DFrac.own 1) v)
    $$ [Hpinned] with #Ipinned
  · inext; iexists _; iexact Hpinned
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%γr, Hγr⟩
  imod inv_alloc (k8sdistAtomN.@"rawLost") ⊤ (rawLostInv γr rawLost_ptr) $$ [HrawLost Hγr] with #IrawLost
  · inext; iunfold rawLostInv; iexists false, ∅; iframe HrawLost Hγr; isplitr
    · ipureintro; intro; rfl
    · ileft; ipureintro; rfl
  have h60' : sint.Z w.Clients' * sint.Z w.Ops' + sint.Z w.Watchers' * sint.Z w.WOps' < 2 ^ 60 := by omega
  wp_apply wp_Run _ (distS (seedSharedL r1 r2) γr) _ acceptS m _ _ clk
    (inOkD c (seedSharedL r1 r2) addrsL.length) libState clockVal (W64 0) E (↑k8sdistClockN) _ _ _ _ _
    (acceptS_lin _) (fun _ _ => by dsimp only [acceptS]; iintro -; ipureintro; trivial) hE lintestN_k8sdistClockN hC hW h31 hO hWO h60'
    $$ [Hcc Hlib Ht0] as %rr %lsl ⟨%Hrr, %lops, Hlops, #Hio, %Hl⟩
  · isplitl [Hcc]
    · iexact Hcc
    isplitr
    · iapply github_com.anishathalye.porcupine.isModel_of_step; iframe Hinit Hstep Heh; ipureintro; exact ⟨Hp, Hsc⟩
    isplitr
    · iunfold lintest.applySpec
      iintro %i
      imodintro
      iintro %Φ' ⟨Hin, Htt⟩ HAU
      iunfold inOkD at Hin
      icases Hin with ⟨%x, %Hx, #Hxc⟩
      obtain ⟨rfl, hga, hfl, hc0, hcn, hin, hpre, hcb⟩ := Hx
      obtain ⟨a, ha⟩ : ∃ a, addrsL[sint.nat x.Client']? = some a := ⟨_, List.getElem?_eq_getElem hcn⟩
      ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
      have hcn' : (sint.nat x.Client' : Int) = sint.Z x.Client' := Int.toNat_of_nonneg hc0
      have hix : 0 ≤ sint.Z x.Client' ∧ sint.Z x.Client' < sint.Z addrs.len := by
        obtain ⟨h1, h2⟩ := Hal
        refine ⟨hc0, ?_⟩
        have : (addrsL.length : Int) = sint.Z addrs.len := by
          rw [h1]; exact Int.toNat_of_nonneg h2
        omega
      wp_auto
      (try simp only [hix, _root_.and_self, ↓reduceIte])
      wp_apply wp_load_slice_index addrs (sint.Z x.Client') addrsL _ a hc0 $$ [] as -
      · iframe #; ipureintro; exact ha
      (try wp_auto)
      wp_bind (App (App (App (App (Val _) (Val _)) (Val _)) (Val _)) (Val _))
      iunfold storeDoOk at Hdo
      iapply Hdo $$ %a %x %ha [Hxc Htt]
      · iframe Hxc Htt; ipureintro; exact ⟨hga, hfl⟩
      inext
      imod HAU with ⟨%S, Hs, Hc⟩
      imodintro
      iexists S
      iframe Hs
      iintro %S' %o Hb
      icases Hb with ⟨Hs', %Hstp⟩
      imod Hc $$ %S' %o [Hs'] with HQ
      · iframe Hs'; ipureintro; exact Hstp
      imodintro
      iintro %v ⟨%so, %Hv, %Hst, #Hio3, %Hob, %Hw200, %Hcmp, Hobj, Htt⟩
      subst Hv
      wp_auto
      cases hcp : so.Compacted'
      · wp_auto
        wp_apply wp_Record c tbl storeRevBound x so.Out' Hob $$ [Hobj]
        · iframe #; iframe Hobj
        (try wp_auto)
        cases hrk : so.RawOK'
        · wp_auto
          wp_apply wp_Bool_Store_raw (k8sdistAtomN.@"rawLost") γr rawLost_ptr as #Hraw
          · iframe #
          (try wp_auto)
          iapply HQ
          iframe Htt
          isplitr
          · ipureintro; exact Hst
          dsimp only [distS]
          isplitr
          · iapply distPlain_of; iexact Hio3
          isplitr
          · iright; iexact Hraw
          ipureintro
          exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
        · wp_auto
          iapply HQ
          iframe Htt
          isplitr
          · ipureintro; exact Hst
          dsimp only [distS]
          isplitr
          · iapply distPlain_of; iexact Hio3
          isplitr
          · ileft; iexact Hio3
          ipureintro
          exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
      · obtain hpp := Hcmp hcp
        wp_auto
        wp_apply wp_PastRead x
        cases hpr : pastReadPubL x
        · have hpn : pinnedReadL x = true := by simpa [hpr] using hpp
          wp_auto
          wp_apply wp_PinnedRead x
          rw [hpn]
          wp_auto
          wp_apply wp_Int64_Add_inv (k8sdistAtomN.@"pinned") pinned_ptr (W64 1) as %_ -
          · iframe #
          (try wp_auto)
          wp_apply wp_Record c tbl storeRevBound x so.Out' Hob $$ [Hobj]
          · iframe #; iframe Hobj
          (try wp_auto)
          cases hrk : so.RawOK'
          · wp_auto
            wp_apply wp_Bool_Store_raw (k8sdistAtomN.@"rawLost") γr rawLost_ptr as #Hraw
            · iframe #
            (try wp_auto)
            iapply HQ
            iframe Htt
            isplitr
            · ipureintro; exact Hst
            dsimp only [distS]
            isplitr
            · iapply distPlain_of; iexact Hio3
            isplitr
            · iright; iexact Hraw
            ipureintro
            exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
          · wp_auto
            iapply HQ
            iframe Htt
            isplitr
            · ipureintro; exact Hst
            dsimp only [distS]
            isplitr
            · iapply distPlain_of; iexact Hio3
            isplitr
            · ileft; iexact Hio3
            ipureintro
            exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
        · wp_auto
          wp_apply wp_Int64_Add_inv (k8sdistAtomN.@"past") past_ptr (W64 1) as %_ -
          · iframe #
          (try wp_auto)
          wp_apply wp_Record c tbl storeRevBound x so.Out' Hob $$ [Hobj]
          · iframe #; iframe Hobj
          (try wp_auto)
          cases hrk : so.RawOK'
          · wp_auto
            wp_apply wp_Bool_Store_raw (k8sdistAtomN.@"rawLost") γr rawLost_ptr as #Hraw
            · iframe #
            (try wp_auto)
            iapply HQ
            iframe Htt
            isplitr
            · ipureintro; exact Hst
            dsimp only [distS]
            isplitr
            · iapply distPlain_of; iexact Hio3
            isplitr
            · iright; iexact Hraw
            ipureintro
            exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
          · wp_auto
            iapply HQ
            iframe Htt
            isplitr
            · ipureintro; exact Hst
            dsimp only [distS]
            isplitr
            · iapply distPlain_of; iexact Hio3
            isplitr
            · ileft; iexact Hio3
            ipureintro
            exact ⟨x, so.Out', rfl, rfl, revsBelow_of x so.Out' Hob (hin so.Out'), hpre, Hw200,
            recBelow_of x so.Out' Hob (hin so.Out') hcb⟩
    isplitr
    · iunfold lintest.genSpecB
      iintro %id
      imodintro
      iintro %Φ' %hid HΦ'
      wp_auto
      wp_apply wp_Gen c tbl storeRevBound id sd.st0'.rv' as %x ⟨%Hx, %Hxr, #Hxc⟩
      · iframe #
      iapply HΦ'
      imodintro
      iunfold inOkD
      iexists x
      iframe Hxc
      ipureintro
      obtain ⟨hga, hfl, hcl⟩ := Hx
      obtain ⟨hrb', hpre, hcb⟩ := Hxr
      have hfn : uint.nat sd.st0'.rv' < 2 ^ 61 := by rw [Hs0rv, Hg0rv]; exact Hrb
      refine ⟨rfl, hga, ?_, ?_, ?_, ?_, hpre, fun hu => Nat.lt_trans (hcb hu) (by decide)⟩
      · rw [← Hs0rv]; exact hfl
      · rw [hcl]; exact hid.1
      · rw [hcl]; obtain ⟨h1, h2⟩ := hid; have : (sint.nat id : Int) = sint.Z id := Int.toNat_of_nonneg h1
        omega
      · intro y
        obtain ⟨ha, hb⟩ := hrb' y
        have hm : max (uint.nat sd.st0'.rv') storeRevBound + 201 ≤ 2 ^ 62 := by
          simp only [storeRevBound]; omega
        exact ⟨fun h r hr => Nat.lt_of_lt_of_le (ha h r hr) hm, fun r h1 h2 => Nat.lt_of_lt_of_le (hb r h1 h2) hm⟩
    iframe Hclk Ht0; dsimp only [distS]; iexact Hlib
  ihave %Hops := distS_opsIoOk_pure (GF := GF) (sem := sem) (package_sem := package_sem) (seedSharedL r1 r2) γr lops $$ Hio
  obtain ⟨xs, Hfa, Hxs⟩ := exists_boxed_xs lops _ Hops
  obtain ⟨Hin, Hfit⟩ := opsInFit_of_boxed (hG := hG) (sem := sem) (package_sem := package_sem) lops (fun o ho => by
    obtain ⟨x, y, h1, h2, h⟩ := Hops o ho; exact ⟨x, y, h1, h2, h.2.2.2.1⟩)
  have HK : wkKeysL.length ≤ 6 := by decide
  have Hls := lin_hist_lists (hG := hG) (sem := sem) (package_sem := package_sem) HK (seedSharedL_in r1 r2)
    (seedSharedL_fit r1 r2) Hin Hfit Hl.2.2.1 Hfa
  have Hxl : xs.length < 2 ^ 48 := by
    have := Hfa.length_eq; have := Hl.2.1; omega
  obtain ⟨Hhok, Hcost⟩ := historyRevs_premises xs Hxl (fun p hp => (Hxs p hp).2.1) (fun p hp => (Hxs p hp).2.2.1)
    (fun p hp hk he => ⟨(Hls p hp hk he).1, Nat.le_trans (Hls p hp hk he).2 HK⟩)
  wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"past") past_ptr as %_ -
  · iframe #
  wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"pinned") pinned_ptr as %_ -
  · iframe #
  ipersist n
  wp_join iprop(∃ s : GoString, comp_ptr ↦ s) at next with [comp] as ⟨%cs, comp⟩
  · wp_if_destruct
    · (try wp_auto)
      wp_apply wp_itoa as %_ -
      wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"past") past_ptr as %_ -
      · iframe #
      wp_apply wp_itoa as %_ -
      wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"pinned") pinned_ptr as %_ -
      · iframe #
      wp_apply wp_itoa as %_ -
      (try wp_auto)
      wp_join_done
    · (try wp_auto)
      wp_join_done
  (try wp_auto)
  ipersist seeded
  ipersist lops
  wp_join iprop(lsl ↦* lops ∗ obs_ptr ↦ obs) at next with [Hlops Hhist obs] as ⟨Hlops, obs⟩
  · wp_if_destruct
    · iframe
    · icases Hhist with (%Hn | #Hh)
      · exact absurd Hn Hif
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply Hh $$ [Hlops]
      · iexact Hlops
      inext
      iintro Hlops
      (try wp_auto)
      (try wp_join_done)
      (try iframe)
  ipersist Hlops
  (try wp_auto)
  wp_apply (wp_HistoryRevs lsl lops xs DFrac.discard Hfa Hhok Hcost (fun p hp => (Hxs p hp).2.2.2.2)) as %rv ⟨-, %R, Hrevs, %HR⟩
  · iframe #
  (try wp_auto)
  obtain ⟨Hsw, Hseed, -, -, Hsit⟩ := seedSharedL_ok r1 r2 hr1g hr12
  ipersist Hh0
  ihave #Hcci : context.isClosedchanInit $$ []
  · iapply context.isClosedchanInit_of_init; iPkgInit
  wp_apply (wp_CheckShared sd hs (seedSharedL r1 r2) rv R lsl lops _ Hwf
    (by rw [Hg0rv]; simp only [storeRevBound] at Hrb; omega) (by omega) HR.2.2 Hl.2.2.2
    (fun o ho => by obtain ⟨x, y, h1, h2, h⟩ := Hops o ho; exact ⟨x, y, h1, h2, h.1⟩))
    $$ [Hrevs Hhs] as %res %mode %Hcs
  · iframe; iframe #
    rw [show (seedSharedL r1 r2).st = ⟨setItemL (setItemL [] (seedItem kA r1)) (seedItem kB r2), r2⟩ from rfl]
    iexact Hst0
  obtain ⟨Hm0, Hm2, Hill⟩ := Hcs
  wp_join iprop(∃ f : GoString, full_ptr ↦ f ∗ mode_ptr ↦ mode) at next with [full mode] as ⟨%fs, full, mode⟩
  · wp_if_destruct
    · (try wp_auto)
      wp_join_done
    · wp_apply (wp_slice_literal (l := [go!"lazy", go!"eager", go!"full"])); isplitr; (· ipureintro; rfl)
      iintro %sn ⟨Hsn, -⟩
      (try wp_auto)
      rw [ite_cond_eq_true _ _ (eq_true ?_)]
      rotate_left
      · refine ⟨Hm0, ?_⟩
        simp [go.arrayLiteralSize]
        have : (max (3 : Int) 0).bmod 18446744073709551616 = 3 := by rfl
        omega
      obtain ⟨v, hv⟩ : ∃ v, [go!"lazy", go!"eager", go!"full"][(sint.Z mode).toNat]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
      wp_apply wp_load_slice_index _ (sint.Z mode) [go!"lazy", go!"eager", go!"full"] (DFrac.own 1) v Hm0
        $$ [Hsn] as -
      · isplitl [Hsn]
        · iexact Hsn
        · ipureintro; exact hv
      (try wp_auto)
      wp_join_done
  have hI : res ≠ go!"Illegal" := fun h => by
    obtain ⟨-, hnl⟩ := Hill h
    obtain ⟨π, hπ⟩ := Hl.2.2.1
    exact hnl (storeLin_shared_linearizable (sem := sem) (package_sem := package_sem) _ R lops xs π Hfa Hsw Hseed
      HR.2.1 hπ)
  (try wp_auto)
  rw [decide_eq_false hI]
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · (try wp_auto)
    wp_apply wp_ended as %_ -
    (try wp_auto)
    iapply HΦ; iexact Hlt
  wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"past") past_ptr as %_ -
  · iframe #
  wp_apply wp_Int64_Load_inv (k8sdistAtomN.@"pinned") pinned_ptr as %_ -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ; iexact Hlt
  wp_apply (wp_FailureFree lsl lops DFrac.discard
    (fun o ho => by obtain ⟨x, y, h1, h2, -⟩ := Hops o ho; exact ⟨x, y, h1, h2⟩)) as %ff ⟨-, %Hff⟩
  · iframe #
  cases ff
  · (try wp_auto)
    iapply HΦ; iexact Hlt
  have Hffl := Hff.1 rfl
  (try wp_auto)
  ihave #Hio2 := distS_opsIoOk_k8s (GF := GF) (sem := sem) (package_sem := package_sem) _ γr lops $$ Hio
  wp_apply wp_Bool_Load_raw (k8sdistAtomN.@"rawLost") γr rawLost_ptr
    (github_com.anishathalye.porcupine.opsIoOk (k8setcd3S (GF := GF) (seedSharedL r1 r2)) lops) as %rl Hrl
  · iframe #
  cases rl
  rotate_left
  · (try wp_auto)
    iapply HΦ; iexact Hlt
  (try wp_auto)
  wp_method_call; wp_call
  (try wp_auto)
  wp_apply (wp_NoForeign sd lsl lops xs DFrac.discard Hfa Hhok Hcost (fun p hp => (Hxs p hp).2.2.2.2))
    as %nf ⟨-, %Hnf⟩
  · iframe #
  cases nf
  · (try wp_auto)
    iapply HΦ; iexact Hlt
  obtain ⟨m, Hm⟩ := Hnf rfl
  have Hlin : github_com.anishathalye.porcupine.Theory.Linearizable (linkv.pM (kSpec (seedSharedL r1 r2)) decOp)
      (github_com.anishathalye.porcupine.histOf lops) := by
    obtain ⟨π, hπ⟩ := Hl.2.2.1
    refine ⟨π, storeLin_real (sem := sem) (package_sem := package_sem) _ lops xs π m Hfa Hsw Hseed
      (by rw [← Hs0rv]; exact Hm) (fun p hp => ?_) hπ⟩
    obtain ⟨o, ho, h1, h2⟩ := forall₂_mem_right Hfa p hp
    exact Hffl o ho p.1 p.2 h1 h2
  ihave #Hio' := Hrl $$ %rfl
  (try wp_auto)
  wp_method_call; wp_call
  (try wp_auto)
  wp_apply (wp_RealCheck sd (seedSharedL r1 r2) lsl lops _ DFrac.discard Hlin Hl.2.2.2 Hffl
    (runOk_seedShared r1 r2 hr1g hr12 (by simp only [storeRevBound] at Hrb; omega))
    (by rw [Hg0rv]; have := Hl.2.1; simp only [storeRevBound] at Hrb; omega) (by omega)) as %rr %Hrr
  · iframe #
    rw [show (seedSharedL r1 r2).st = ⟨setItemL (setItemL [] (seedItem kA r1)) (seedItem kB r2), r2⟩ from rfl]
    iexact Hst0
  (try wp_auto)
  rw [decide_eq_false Hrr.1]
  (try wp_auto)
  wp_if_destruct <;> (try wp_auto) <;> (iapply HΦ; iexact Hlt)

end proof

end k8s_dist
end EtcdGrove
end Perennial
