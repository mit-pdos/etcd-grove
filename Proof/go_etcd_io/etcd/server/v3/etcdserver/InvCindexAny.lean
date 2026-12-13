/-
**A meta reader with no view** (#85, h25, 2026-12-04; ledger 2026-12-04, coordinator-E #85 7426660907):
the reader `schema.DetectSchemaVersion` needs, which discards what it reads of the consistent index and
term. Lean-first (no Rocq counterpart).

- `metaRangeAny r keyName Tok`: `UnsafeRange` of the reader `r` on a meta key, holding the token `Tok`,
  returns no value or one value `u64Be x`, for some `x` (`metaValsA Tok vs x`): what Go needs for
  `binary.BigEndian.Uint64` not to panic, and nothing about which value.
- `metaReaderAny r Tok`: the reads of the two keys (`consistent_index`, `term`) are such reads.
- `claimRangeSpec r Tok` (lease timing S5 stage B, 2026-12-07): `UnsafeRange` of the reader `r` on the
  lease-primary claim's key (limit 0), holding `Tok`, returns values as `svValsA` (none, or a first one of any
  bytes): `schema.UnsafeReadLeasePrimaryClaim`'s read.
- `metaReadTxAny rt RT`: `metaReadTx` with `metaReaderAny` in place of a view's reader (`RLock` takes
  `RT`, gives `Tok`; the raw `storageVersion` read `svRangeSpec`; the raw claim read `claimRangeSpec`;
  `RUnlock` gives `RT` back).

Its reads of the consistent index's keys are weaker than `InvCindex.lean`'s view-based reader's (until
2026-12-07 `metaReadTx_any` derived `metaReadTxAny` from `metaReadTx` with a view's opener; deleted with
the claim clause, which `metaReadTx` does not have: ledger 2026-12-07). The other way, for a proof over the view-based specs
(`UnsafeDetectSchemaVersion.spec`), a **ghost view of the last value read** (`metaAnyView_alloc`,
`metaReaderAny_view`, `metaAnyView_open`): a ghost variable `γ` of a `MetaCI`, half in an invariant (the
opener's), half with the token; each read sets it to what it returned before the caller's read
update opens the view, so the update reads exactly that value.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `UnsafeRange` of the reader `r` on a meta key (bucket `Meta`, the key's name, no end key, no limit),
holding the reader's token `Tok` (lent, given back with the result), returns no value or one value, the
encoding `u64Be x` of some `x`, readable while `Tok` is held (`metaValsA Tok vs x`). -/
def metaRangeAny (r : GoInterfaceOk) (keyName : GoString) (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ keyName -∗ Tok -∗
    (∀ (ks vs : GoSlice), (∃ x : w64, metaValsA Tok vs x) ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- `r` is an `UnsafeReader` whose reads of the consistent index's two keys, holding `Tok`, return no
value or an 8-byte one (`metaRangeAny`; persistent). -/
def metaReaderAny (r : GoInterfaceOk) (Tok : IProp GF) : IProp GF :=
  iprop(□ metaRangeAny r schema.ciKeyBytes Tok ∗ □ metaRangeAny r schema.termKeyBytes Tok)

instance metaReaderAny_persistent (r : GoInterfaceOk) (Tok : IProp GF) :
    Persistent (metaReaderAny r Tok) := by
  unfold metaReaderAny; infer_instance

/-- (lease timing S5 stage B, 2026-12-07) `UnsafeRange` of the reader `r` on the lease-primary claim's key
(bucket `Meta`, `MetaLeasePrimaryClaimName`'s bytes, no end key, no limit), holding the reader's token `Tok`
(lent, given back with the result), returns no value or some values, the first readable while `Tok` is held,
any bytes (`svValsA`; what the key holds is no hook's). -/
def claimRangeSpec (r : GoInterfaceOk) (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ schema.leasePrimaryClaimKeyBytes -∗ Tok -∗
    (∀ (ks vs : GoSlice), svValsA Tok vs ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- `rt` is a `ReadTx` for the reader's token `RT` (as `metaReadTx`, with no view): `RLock` takes `RT` and
gives a token `Tok` of the locked read, under which its reads of the two keys are `metaReaderAny`'s, its
raw read of `storageVersion` is `svRangeSpec`'s and of the lease-primary claim `claimRangeSpec`'s (2026-12-07),
and `RUnlock` takes `Tok` back for `RT`. -/
def metaReadTxAny (rt : GoInterfaceOk) (RT : IProp GF) : IProp GF :=
  iprop(□ ({{ RT }} (App (Val #(methods rt.ty go!"RLock" rt.v)) (Val #()))
    {{ RET #(); ∃ Tok : IProp GF, Tok ∗ metaReaderAny rt Tok ∗ □ svRangeSpec rt Tok ∗
        □ claimRangeSpec rt Tok ∗
        □ ({{ Tok }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); RT }}) }}))

instance metaReadTxAny_persistent (rt : GoInterfaceOk) (RT : IProp GF) :
    Persistent (metaReadTxAny rt RT) := by
  unfold metaReadTxAny; infer_instance

/-- A value read under `A` is readable under `A'`, if `A'` lends `A` and takes it back. -/
theorem metaValsA_conv (A A' : IProp GF) (vs : GoSlice) (x : w64) :
    □ (A' -∗ A ∗ (A -∗ A')) ⊢ metaValsA A vs x -∗ metaValsA A' vs x := by
  iintro #Hc Hv
  unfold metaValsA
  by_cases h : x = W64 0
  · simp only [h, ↓reduceIte]
    iexact Hv
  · simp only [h, ↓reduceIte]
    icases Hv with ⟨%s, #Hs, #Hacc⟩
    iexists s
    iframe Hs
    iintro !> HA'
    icases Hc $$ HA' with ⟨HA, Hback⟩
    icases Hacc $$ HA with ⟨%dq, Hsl, Hb⟩
    iexists dq
    iframe Hsl
    iintro Hsl
    iapply Hback
    iapply Hb $$ Hsl

/-- **A view's read is a read of some 8-byte value** (with the view's opener). -/
theorem metaRangeSpec_any (r : GoInterfaceOk) (keyName : GoString) (sel : MetaCI → w64) (E : CoPset)
    (View : MetaCI → IProp GF) (Tok : IProp GF) :
    metaViewOpen E View ⊢ □ metaRangeSpec r keyName sel E View (fun _ => iprop(True)) Tok -∗
      metaRangeAny r keyName Tok := by
  iintro #Ho #Hr
  unfold metaRangeAny
  iintro %b %key %Φ #HM #Hk HT HΦ
  iunfold metaRangeSpec at Hr
  iapply Hr $$ %b %key %Φ HM Hk HT
  iapply readAU_of_open $$ Ho
  iintro %m %ks %vs ⟨#Hv, HT⟩
  iapply HΦ
  iframe HT
  iexists (sel m)
  iapply metaValsA_conv $$ [] Hv
  iintro !> HT
  iframe HT
  iintro ⟨-, HT⟩
  iexact HT

/-! ## The ghost view of the last value read -/

/-- The namespace of the ghost view's invariant. -/
def metaAnyN : Namespace := nroot .@ "etcdserver_meta_any_view"

/-- The ghost view: half of the ghost variable `γ`. -/
def metaAnyView (γ : GName) (m : MetaCI) : IProp GF :=
  dghostVar γ (DFrac.own (1 : Qp).half) m

instance metaAnyView_timeless (γ : GName) (m : MetaCI) : Timeless (metaAnyView (GF := GF) γ m) := by
  unfold metaAnyView; infer_instance

/-- The ghost view's invariant: the opener's half. -/
def metaAnyInv (γ : GName) : IProp GF :=
  inv metaAnyN iprop(∃ m : MetaCI, metaAnyView γ m)

instance metaAnyInv_persistent (γ : GName) : Persistent (metaAnyInv (GF := GF) γ) := by
  unfold metaAnyInv; infer_instance

/-- A new ghost view: its invariant and the reader's half. -/
theorem metaAnyView_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ γ : GName, metaAnyInv (GF := GF) γ ∗ ∃ m : MetaCI, metaAnyView γ m := by
  imod (dghostVar_alloc (GF := GF) ((W64 0, W64 0) : MetaCI)) with ⟨%γ, Hg⟩
  icases (dghostVar_split (GF := GF) γ ((W64 0, W64 0) : MetaCI)
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hg] with ⟨Hg1, Hg2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
  imod inv_alloc metaAnyN E iprop(∃ m : MetaCI, metaAnyView (GF := GF) γ m) $$ [Hg1] with #Hinv
  · inext; iexists ((W64 0, W64 0) : MetaCI); unfold metaAnyView; iexact Hg1
  imodintro
  iexists γ
  unfold metaAnyInv
  iframe Hinv
  iexists ((W64 0, W64 0) : MetaCI)
  unfold metaAnyView
  iexact Hg2

/-- **The ghost view's opener**: the invariant's half, opened at `⊤ \ metaAnyN`. -/
theorem metaAnyView_open (γ : GName) :
    metaAnyInv (GF := GF) γ ⊢ metaViewOpen (⊤ \ ↑metaAnyN) (metaAnyView γ) := by
  iintro #Hinv
  unfold metaViewOpen
  iintro !>
  unfold metaAnyInv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hcl⟩
  icases Hi with >Hi
  icases Hi with ⟨%m, Hg⟩
  imodintro
  iexists m
  iframe Hg
  iintro Hg
  iapply Hcl
  inext
  iexists m
  iexact Hg

/-- **A read of some 8-byte value is a read of the ghost view** (the reader's half with the token): the read
sets the view to the value it returned (`set m x`, whose `sel` is `x`) before the caller's update opens it. -/
theorem metaRangeAny_view (r : GoInterfaceOk) (keyName : GoString) (sel : MetaCI → w64)
    (set : MetaCI → w64 → MetaCI) (hsel : ∀ m x, sel (set m x) = x) (γ : GName) (Tok : IProp GF) :
    metaAnyInv γ ⊢ □ metaRangeAny r keyName Tok -∗
      metaRangeSpec r keyName sel (⊤ \ ↑metaAnyN) (metaAnyView γ) (fun _ => iprop(True))
        iprop(Tok ∗ ∃ m : MetaCI, metaAnyView γ m) := by
  iintro #Hinv #Hr
  unfold metaRangeSpec
  iintro %b %key %Φ #HM #Hk ⟨HT, %m0, Hg⟩ HAU
  iapply wp_fupd
  iunfold metaRangeAny at Hr
  iapply Hr $$ %b %key %(fun v => iprop(|={⊤}=> Φ v)) HM Hk HT
  iintro %ks %vs ⟨⟨%x, #Hv⟩, HT⟩
  unfold metaAnyInv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hcl⟩
  icases Hi with >Hi
  icases Hi with ⟨%m1, Hg1⟩
  unfold metaAnyView
  imod dghostVar_update_halves (set m0 x) γ m0 m1 $$ Hg Hg1 with ⟨Hg, Hg1⟩
  imod Hcl $$ [Hg1] with -
  · inext; iexists (set m0 x); iexact Hg1
  unfold readAU
  imod HAU with ⟨%m, Hv', Hclose⟩
  ihave %Heq := dghostVar_agree γ (set m0 x) _ m _ $$ Hg Hv'
  subst Heq
  imod Hclose $$ Hv' with HΨ
  imodintro
  iapply HΨ $$ %ks %vs
  rw [hsel]
  isplitr [HT Hg]
  · iapply metaValsA_conv $$ [] Hv
    iintro !> ⟨-, HT, HG⟩
    iframe HT
    iintro HT
    iframe HT HG
  · iframe HT
    iexists (set m0 x)
    iexact Hg

/-- **`metaReaderAny` is a reader of the ghost view** (`metaRangeAny_view` at each key). -/
theorem metaReaderAny_view (r : GoInterfaceOk) (γ : GName) (Tok : IProp GF) :
    metaAnyInv γ ⊢ metaReaderAny r Tok -∗
      metaReader r (⊤ \ ↑metaAnyN) (metaAnyView γ) (fun _ => iprop(True))
        iprop(Tok ∗ ∃ m : MetaCI, metaAnyView γ m) := by
  iintro #Hinv #Hrd
  iunfold metaReaderAny at Hrd
  icases Hrd with ⟨#H1, #H2⟩
  unfold metaReader
  isplitr
  · iintro !>
    iapply metaRangeAny_view r schema.ciKeyBytes Prod.fst (fun m x => (x, m.2)) (fun _ _ => rfl) γ Tok
      $$ Hinv H1
  · iintro !>
    iapply metaRangeAny_view r schema.termKeyBytes Prod.snd (fun m x => (m.1, x)) (fun _ _ => rfl) γ Tok
      $$ Hinv H2

end defs

end EtcdGrove
end Perennial
