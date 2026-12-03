/-
**resolver's registry, frozen by grpc's initializer** (#81 grpc registry, 2026-12-03;
`/shared/tmp/zeldovich-proving-3/grpc/d7/REGISTRY.md`, option (1)): the laws of `regR`, the init-time
resource of `resolver`'s map `m` (`cache/v3/Base.lean`).

* `wp_reg_insert_pt`, `wp_reg_insert_other`: a registering initializer's insert (`resolver.Register`, from
  the `init`s of `internal/resolver/passthrough` and `unix`). The initializer runs knowing its own package
  is not initialized (`ownInitLb (pkgInitOff [self] g) σ0`, `wp_package_init_lb_self`), which refutes the
  frozen state (it holds a lower bound of both registering packages initialized).
* `resolver_freeze`: grpc's initializer, after both registering packages' (lower bounds of them
  initialized), takes the map out of the init-time invariant for good (`resolverRegistry M`, with
  `regFrozen M`: `passthrough`'s fact says its builder is registered).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace grpcResolver

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.cache.v3 (initInv)
open _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.resolver
  (mapN isPtBuilder regKeysOk regFrozen regR resolverRegistry passthroughInit)

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

instance ownGoStateLb_timeless (σ : GMap GoString Bool) : Timeless (ownGoStateLb (GF := GF) σ) := by
  letI := GoStateGS.package_mono_allG (GF := GF)
  unfold ownGoStateLb; infer_instance

instance regR_timeless (mp : Loc) (γW : GName) : Timeless (regR (hG := hG) mp γW) := by
  unfold regR; infer_instance

/-- **The registry's resource at `resolver`'s initializer**: open, nothing registered, `γW` whole and
`false`. -/
theorem regR_alloc (mp : Loc) :
    ⊢ (mp ↦$ (∅ : GMap GoString GoInterface) : IProp GF) ==∗ ∃ γW, regR (hG := hG) mp γW := by
  iintro Hm
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γW, HW⟩
  imodintro
  iexists γW
  unfold regR
  ileft
  iexists ∅
  iframe Hm
  isplitl []
  · ipureintro
    exact ⟨rfl, fun _ h => by cases h⟩
  · ileft; iexact HW

/-- The two registering packages. -/
abbrev regPkgs : List GoString :=
  [pkg_id.google_golang_org.grpc.internal.resolver.passthrough,
   pkg_id.google_golang_org.grpc.internal.resolver.unix]

/-- The frozen state, with a registering initializer's package state: impossible. -/
theorem regFrozen_refute (self : GoString) (hself : self ∈ regPkgs) (g : GoString → IProp GF)
    (σ : GMap GoString Bool) :
    ⊢ ownGoStateLb (GMap.singleton pkg_id.google_golang_org.grpc.internal.resolver.passthrough true) -∗
      ownGoStateLb (GMap.singleton pkg_id.google_golang_org.grpc.internal.resolver.unix true) -∗
      ownGoState σ -∗ □ EtcdGrove.initsOk (pkgInitOff [self] g) σ -∗ False := by
  iintro #Hl1 #Hl2 Hg #Hok
  unfold EtcdGrove.initsOk
  ihave %Hn := initsOff_not_inited [self] g σ $$ Hok
  have hs : σ !! self ≠ some true := Hn self (List.mem_singleton_self _)
  rcases List.mem_cons.mp hself with rfl | h
  · ihave %Hle := ownGoStateLb_le _ σ $$ Hl1 Hg
    exact absurd (Hle _ (by simp)) hs
  · rw [List.mem_singleton] at h
    subst h
    ihave %Hle := ownGoStateLb_le _ σ $$ Hl2 Hg
    exact absurd (Hle _ (by simp)) hs

/-- **`passthrough`'s registration** (`resolver.Register(&passthroughBuilder{})`): the insert of its
builder at `"passthrough"`; afterwards `γW` is discarded at `true` (`passthrough`'s fact). -/
theorem wp_reg_insert_pt (self : GoString) (hself : self ∈ regPkgs) (mp : Loc) (γI γW : GName)
    (v : GoInterface) (hv : isPtBuilder v) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ inv mapN (initInv (hG := hG) (regR mp γW) γI) ∗ EtcdGrove.ownInitLb (pkgInitOff [self] g) σ0 }}
      (App (App (App (Val (map.insert go.string)) (Val #mp)) (Val #(go!"passthrough" : GoString)))
        (Val #v))
    {{ RET #(); EtcdGrove.ownInitLb (pkgInitOff [self] g) σ0 ∗ dghostVar γW DFrac.discard true }} := by
  iintro %Φ ⟨#Hinv, Hown⟩ HΦ
  unfold EtcdGrove.ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  iapply fupd_wp
  imod (EtcdGrove.grpcInternal.initInv_acc mapN ⊤ CoPset.subseteq_top _ γI σ) $$ Hinv Hg
    with ⟨HR, Hback⟩
  unfold regR
  icases HR with (⟨%M, Hm, %Hk, Hw⟩ | ⟨#Hl1, #Hl2, %M, #Hm, %Hf⟩)
  · ihave Hw : |==> dghostVar γW DFrac.discard true $$ [Hw]
    · icases Hw with (Hw | ⟨Hw, -⟩)
      · imod dghostVar_update true γW false $$ Hw with Hw
        iapply dghostVar_persist $$ Hw
      · imodintro; iexact Hw
    imod Hw with #Hw
    imodintro
    iapply wp_fupd
    wp_apply (wp_mapInsert go.string mp M (go!"passthrough" : GoString) v) $$ Hm as Hm
    imod Hback $$ [Hm] with Hg
    · ileft
      iexists _
      iframe Hm
      isplitl []
      · ipureintro
        refine ⟨?_, ?_⟩
        · rw [GMap.lookup_insert_ne _ _ (by decide)]; exact Hk.1
        · intro v' h; rw [GMap.lookup_insert] at h; cases h; exact hv
      · iright; iframe Hw; ipureintro; exact ⟨v, GMap.lookup_insert _ _ _⟩
    imodintro
    iapply HΦ
    iframe Hw
    iexists σ; iframe Hg Hok; ipureintro; exact Hle
  · imod Hback $$ [] with Hg
    · iright; iframe Hl1 Hl2; iexists M; iframe Hm; ipureintro; exact Hf
    iexfalso
    iapply regFrozen_refute self hself g σ $$ Hl1 Hl2 Hg Hok

/-- **Another registration** (`unix`'s, at `"unix"` and `"unix-abstract"`): the insert of a builder at
a scheme neither empty nor `"passthrough"`. -/
theorem wp_reg_insert_other (self : GoString) (hself : self ∈ regPkgs) (mp : Loc) (γI γW : GName)
    (k : GoString) (v : GoInterface) (hk : k ≠ [] ∧ k ≠ go!"passthrough")
    (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ inv mapN (initInv (hG := hG) (regR mp γW) γI) ∗ EtcdGrove.ownInitLb (pkgInitOff [self] g) σ0 }}
      (App (App (App (Val (map.insert go.string)) (Val #mp)) (Val #k)) (Val #v))
    {{ RET #(); EtcdGrove.ownInitLb (pkgInitOff [self] g) σ0 }} := by
  iintro %Φ ⟨#Hinv, Hown⟩ HΦ
  unfold EtcdGrove.ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  iapply fupd_wp
  imod (EtcdGrove.grpcInternal.initInv_acc mapN ⊤ CoPset.subseteq_top _ γI σ) $$ Hinv Hg
    with ⟨HR, Hback⟩
  unfold regR
  icases HR with (⟨%M, Hm, %Hkk, Hw⟩ | ⟨#Hl1, #Hl2, %M, #Hm, %Hf⟩)
  · imodintro
    iapply wp_fupd
    wp_apply (wp_mapInsert go.string mp M k v) $$ Hm as Hm
    imod Hback $$ [Hm Hw] with Hg
    · ileft
      iexists _
      iframe Hm
      isplitl []
      · ipureintro
        refine ⟨?_, ?_⟩
        · rw [GMap.lookup_insert_ne _ _ hk.1]; exact Hkk.1
        · intro v' h; rw [GMap.lookup_insert_ne _ _ hk.2] at h; exact Hkk.2 v' h
      · icases Hw with (Hw | ⟨Hw, %Hp⟩)
        · ileft; iexact Hw
        · iright; iframe Hw; ipureintro
          obtain ⟨v', h⟩ := Hp
          exact ⟨v', by rw [GMap.lookup_insert_ne _ _ hk.2]; exact h⟩
    imodintro
    iapply HΦ
    iexists σ; iframe Hg Hok; ipureintro; exact Hle
  · imod Hback $$ [] with Hg
    · iright; iframe Hl1 Hl2; iexists M; iframe Hm; ipureintro; exact Hf
    iexfalso
    iapply regFrozen_refute self hself g σ $$ Hl1 Hl2 Hg Hok

/-- **grpc's initializer freezes the registry**: after `passthrough`'s and `unix`'s initializers (the
lower bounds), the map is taken out of the init-time invariant for good, read-only, with
`passthrough`'s builder registered (`passthrough`'s fact) and no builder at the empty scheme. -/
theorem resolver_freeze (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    ⊢ passthroughInit (hG := hG) -∗
      ownGoStateLb (GMap.singleton pkg_id.google_golang_org.grpc.internal.resolver.passthrough true) -∗
      ownGoStateLb (GMap.singleton pkg_id.google_golang_org.grpc.internal.resolver.unix true) -∗
      EtcdGrove.ownInitLb g σ0 ={⊤}=∗
      EtcdGrove.ownInitLb g σ0 ∗ ∃ M, resolverRegistry M ∗ ⌜regFrozen M⌝ := by
  iintro #Hpt #Hl1 #Hl2 Hown
  unfold passthroughInit
  icases Hpt with ⟨%mp, %γI, %γW, #Hmr, #Hinv, #HW⟩
  unfold EtcdGrove.ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  imod (EtcdGrove.grpcInternal.initInv_acc mapN ⊤ CoPset.subseteq_top _ γI σ) $$ Hinv Hg
    with ⟨HR, Hback⟩
  unfold regR
  icases HR with (⟨%M, Hm, %Hk, Hw⟩ | ⟨-, -, %M, #Hm, %Hf⟩)
  · icases Hw with (Hw | ⟨-, %Hp⟩)
    · icases dghostVar_valid_2 $$ Hw HW with %H
      exfalso
      have := DFrac.valid_own_op H.1
      simp at this
    have Hf : regFrozen M := by
      obtain ⟨v, hv⟩ := Hp
      exact ⟨Hk.1, v, hv, Hk.2 v hv⟩
    imod ownMap_persist mp _ M $$ Hm with #Hm
    imod Hback $$ [] with Hg
    · iright; iframe Hl1 Hl2; iexists M; iframe Hm; ipureintro; exact Hf
    imodintro
    isplitl [Hg]
    · iexists σ; iframe Hg Hok; ipureintro; exact Hle
    iexists M
    isplitl []
    · unfold resolverRegistry; iexists mp; iframe Hmr Hm
    ipureintro; exact Hf
  · imod Hback $$ [] with Hg
    · iright; iframe Hl1 Hl2; iexists M; iframe Hm; ipureintro; exact Hf
    imodintro
    isplitl [Hg]
    · iexists σ; iframe Hg Hok; ipureintro; exact Hle
    iexists M
    isplitl []
    · unfold resolverRegistry; iexists mp; iframe Hmr Hm
    ipureintro; exact Hf

end laws

end grpcResolver
end EtcdGrove
end Perennial
