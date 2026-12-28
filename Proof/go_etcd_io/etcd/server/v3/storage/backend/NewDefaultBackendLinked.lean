/- NewDefaultBackend as called by etcdutl with one mmap size option. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.WithMmapSize
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.HooksLaws

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

private theorem newBackend_plain (h : backend.newBackend.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗ fileHolds cfg.Path' D ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames),
        ⌜r = #b⌝ ∗ newPostK γ P W Pk K b D ∗
          hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ bPath γ.db cfg.Path' ∗ threadTok) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  have h' := h cfg P D W Pk K .plain (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
  simp only [newFileM, newOutM, BModeF.at, BMode.tagOf] at h'
  iintro %Φ ⟨Hpk, Hzl, Hf, Hc, Hh, Hv, Hmk, Ht⟩ HΦ
  iapply h' $$ [Hpk Hzl Hf Hc Hh Hv Hmk Ht]
  · iframe Hpk Hzl Hf Hc Hh Hv Ht
    iapply fresh_R P D W Pk K (fun (_ : Fs.Ino) => (.plain : BMode HasLC.hasLC GF))
    iapply fresh_hkc P D W Pk K (fun (_ : Fs.Ino) γ => kbIcM P W Pk (.plain : BMode HasLC.hasLC GF) γ)
    iintro %i0 %γ Hin
    imod Hmk $$ %γ Hin with ⟨HW, HPk, HK⟩
    imodintro
    iframe HW HPk HK
    simp only [kbIcM]
    itrivial
  inext
  iintro %r Hr
  iapply HΦ
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, Hh, Hbf, Ht, Hbp, -⟩ | Hbad)
  · ileft
    iexists b, γ
    iframe Hh Hbf Hbp Ht
    isplitr
    · ipureintro; exact Hr
    rw [newPostK_eq]
    iexact Hp
  · iright; iexact Hbad


/-- The singleton option overrides the initial mapping size and leaves
the default logger, batch limit, sync flags, timeout and nil hooks intact.
Use the plain backend contract for the copied database. -/
theorem backend.NewDefaultBackend.wp_withFile
    (X : GoString → Data → IProp GF) (Y : VDB → GoString → IProp GF)
    (hNB : ∀ (cfg : BackendConfig) (P : BParams) (D : Data) (W Pk K : BNames → IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
          zapLoggerOrNil cfg.Logger' ∗ X cfg.Path' D ∗
          ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
            sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
          hooksOk P W Pk cfg.Hooks' ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
        (App (Val (@! newBackend)) (Val #cfg))
      {{ (r : val), RET r;
          (∃ (b : Loc) (γ : BNames),
            ⌜r = #b⌝ ∗ newPostK γ P W Pk K b D ∗
              hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ Y γ.db cfg.Path' ∗ threadTok) ∨
          ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }})
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (lg : Loc) (path : GoString) (opts : GoSlice) (dq : DFrac) (f : GoFunc) (size : w64)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      opts ↦*{dq} [f] ∗ mmapSizeOption f size ∗ zapLoggerOrNil lg ∗ X path D ∗
      ⌜P.WfAt D ∧ P.limit = W64 10000 ∧ sint.Z size ≤ 0xFFFFFFFFFFFF⌝ ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
    (App (App (App (Val (@! NewDefaultBackend)) (Val #lg)) (Val #path)) (Val #opts))
  {{ (r : val), RET r; opts ↦*{dq} [f] ∗
      ((∃ (b : Loc) (γ : BNames),
        ⌜r = #(interface.mkOk (go.GoType.PointerType backend.ty) #b)⌝ ∗ newPostK γ P W Pk K b D ∗
          hooksAt b GoInterface.nil ∗ bFile γ path ∗ Y γ.db path ∗ threadTok) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝) }} := by
  wp_start as ⟨Hopts, #Hf, #Hzl, Hfile, %HP, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply backend.DefaultBackendConfig.wp_proof lg $$ Hpkg as %c %hc
  ihave %hl := ownSlice_len _ _ _ $$ Hopts
  have hlen : sint.Z opts.len = 1 := by simp only [List.length_singleton] at hl; word
  ihave %hn := typedPointsto_not_null _ _ _ $$ bcfg
  ihave HI : (∃ (j : w64) (g : GoFunc),
    "i" ∷ i_ptr ↦ j ∗ "opt" ∷ opt_ptr ↦ g ∗
    "Hcfg" ∷ bcfg_ptr ↦ ({c with Path' := path, MmapSize' := if j = W64 0 then c.MmapSize' else size} : BackendConfig) ∗
    "%hj" ∷ ⌜j = W64 0 ∨ j = W64 1⌝ : IProp GF) $$ [i opt bcfg]
  · iexists W64 0, zero_val GoFunc
    simp only [↓reduceIte]
    iframe
    ipureintro; exact Or.inl trivial
  wp_for HI
  wp_if_destruct
  · have he : j = W64 0 := by word
    subst j
    simp only [↓reduceIte]
    have h0 : 0 ≤ sint.Z (W64 0) := by decide
    have h1 : sint.Z (W64 0) < sint.Z opts.len := by word
    try simp only [h0, h1, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := BackendConfigOption.ty) opts (sint.Z (W64 0)) [f] dq f h0)
      $$ [Hopts] as Hopts
    · iframe; ipureintro; rfl
    iStructNamed Hcfg
    iunfold mmapSizeOption at Hf
    wp_apply Hf $$ MmapSize as MmapSize
    try wp_auto
    wp_for_post
    iframe
    iexists W64 1, f
    simp only [show W64 0 + W64 1 = W64 1 by rfl, ite_eq_right (show W64 1 ≠ W64 0 by decide)]
    iframe
    isplitl
    · iapply typedPointsto_combine _ _ _ hn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
      try itrivial
    ipureintro; exact Or.inr trivial
  · have he : j ≠ W64 0 := by word
    rw [ite_eq_right he]
    let cfg : BackendConfig := { c with Path' := path, MmapSize' := size }
    have h' := hNB cfg P D W Pk K
    obtain ⟨-, hlim, -, hlg, -, hh, hml, hfs, -, ht⟩ := hc
    simp only [
      show cfg.Logger' = lg from hlg, show cfg.Path' = path from rfl,
      show cfg.Hooks' = GoInterface.nil from hh] at h'
    wp_apply h' $$ [Hfile Hmk Htok] as %r Hr
    · iframe Hzl Hfile Hvoff Htok
      isplitr
      · ipureintro; exact ⟨HP.1, HP.2.1.trans hlim.symm, hml, ht, HP.2.2⟩
      isplitr
      · iapply hooksOk_nil
      iexact Hmk
    icases Hr with (⟨%b, %γ, %hr, Hp, Hh, Hbf, Hbp, Ht⟩ | %Hpan)
    · subst r
      wp_auto
      iapply HΦ
      iframe Hopts
      ileft
      iexists b, γ
      iframe Hh Hbf Hbp Ht
      isplitr
      · ipureintro; rfl
      iexact Hp
    · obtain ⟨Hno, pv, rfl⟩ := Hpan
      wp_auto
      iapply HΦ
      iframe Hopts
      iright
      ipureintro; exact ⟨Hno, _, rfl⟩

theorem backend.NewDefaultBackend.wp_proof
    (hNB : backend.newBackend.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (lg : Loc) (path : GoString) (opts : GoSlice) (dq : DFrac) (f : GoFunc) (size : w64)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      opts ↦*{dq} [f] ∗ mmapSizeOption f size ∗ zapLoggerOrNil lg ∗ fileHolds path D ∗
      ⌜P.WfAt D ∧ P.limit = W64 10000 ∧ sint.Z size ≤ 0xFFFFFFFFFFFF⌝ ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
    (App (App (App (Val (@! NewDefaultBackend)) (Val #lg)) (Val #path)) (Val #opts))
  {{ (r : val), RET r; opts ↦*{dq} [f] ∗
      ((∃ (b : Loc) (γ : BNames),
        ⌜r = #(interface.mkOk (go.GoType.PointerType backend.ty) #b)⌝ ∗ newPostK γ P W Pk K b D ∗
          hooksAt b GoInterface.nil ∗ bFile γ path ∗ bPath γ.db path ∗ threadTok) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝) }} := by
  exact backend.NewDefaultBackend.wp_withFile fileHolds bPath
    (newBackend_plain hNB)
    lg path opts dq f size P D W Pk K

end Perennial.EtcdGrove
