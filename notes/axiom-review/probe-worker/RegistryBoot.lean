import Proof.encoding.json.Init
import Proof.encoding.json.Registry
import Proof.runtime.PkgInitFirst

noncomputable section
namespace Perennial.encoding.json
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove
set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- A process which will never call SetCodec can freeze the spare half at
nil. Every decoder can then use the same fact, including concurrent readers. -/
def codecDirect : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    (∃ γm, sync.isMutex γm (globalAddr encoding.json.codecMu) codecInv) ∗
    globalAddr encoding.json.codec ↦□ (null : Loc))

instance codecDirect_persistent : Persistent (codecDirect (GF := GF)) := by
  unfold codecDirect; infer_instance

/-- The nil fact fixes the value read under the lock. Give the entire
lock invariant back so a later reader can use the same argument. -/
theorem codecDirect_read (c : Loc) :
    codecDirect (GF := GF) ∗
      typedPointsto (globalAddr encoding.json.codec) c (DFrac.own (1 : Qp).half) ⊢
    iprop(⌜c = null⌝ ∗ codecInv (GF := GF)) := by
  unfold codecDirect codecInv
  iintro ⟨⟨-, -, #Hnil⟩, Hc⟩
  icombine Hc Hnil gives %Heq
  subst c
  isplitr
  · ipureintro; rfl
  iexists null
  iexact Hc

variable [package_sem : encoding.json.Assumptions]

/-- The caller must identify the first call in the initialization graph.
Ordinary repeated package initialization gives no fresh registry. -/
theorem boot_direct [HasExt reflectExt] (gA G : GoString → IProp GF)
    (hA : gA pkg_id.encoding.json ⊢ iprop(False)) (hAB : ∀ p, gA p ⊢ G p)
    (hk : GetIsPkgInitProp pkg_id.encoding.json G) :
    {{ ownInitializing gA }}
      (App (Val encoding.json.initialize') (Val #()))
    {{ RET #(); ownInitializing G ∗ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
        codecDirect (GF := GF) }} := by
  wp_start as Hown
  iapply wp_package_init_first (gA := gA) (gB := G) (gC := G)
    (hA := hA) (hAB := hAB) (heq := hk.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codec _ as Hcodec
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codecMu _ as HcodecMu
  wp_apply io.wp_initialize' _ hk.2.2.2.1 $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply sync.wp_initialize' _ hk.2.2.1 $$ Hown as ⟨Hown, #Hd1⟩
  wp_apply reflect.wp_initialize' _ hk.2.1 $$ Hown as ⟨Hown, #Hd0⟩
  try wp_auto
  icases (typedPointsto_half_split (globalAddr encoding.json.codec) (null : Loc) 1).1 $$ Hcodec
    with ⟨Hh1, Hh2⟩
  imod (sync.init_Mutex (GF := GF) codecInv ⊤ (globalAddr encoding.json.codecMu))
    $$ HcodecMu [Hh1] with #Hmu
  · inext
    unfold codecInv
    iexists null
    iexact Hh1
  imod (typedPointsto_dfractional (GF := GF) _ (null : Loc)).dfractional_persist _ $$ Hh2 with #Hkeep
  imodintro
  iframe Hown
  isplitr
  · unfold codecDirect
    iframe Hd1 Hmu Hkeep
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  is_pkg_init_finish

#print axioms codecDirect_read
#print axioms boot_direct
end Perennial.encoding.json
