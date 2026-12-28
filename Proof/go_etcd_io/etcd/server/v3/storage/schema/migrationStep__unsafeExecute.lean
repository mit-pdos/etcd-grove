/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/migrationStep__unsafeExecute.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.migrationStep__unsafeExecute
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ActionList__unsafeExecute
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.setKeyAction__unsafeDo
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.deleteKeyAction__unsafeDo
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeSetStorageVersion
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The storage version's actions (`svAct`), over the caller's triples of the batch transaction at its key: neither
fails. -/
private theorem svAct_does
    (hSet : schema.setKeyAction.unsafeDo.spec (GF := GF) (hG := hG))
    (hDel : schema.deleteKeyAction.unsafeDo.spec (GF := GF) (hG := hG))
    (tx : GoInterfaceOk) (SV V : GoString → Prop) (Tok : IProp GF) (hV : V []) (a : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ svAct a ∗
      □ schema.svRangeSpecIn tx SV Tok ∗ schema.svPutSpec tx V Tok ∗ schema.svDeleteSpec tx Tok ⊢
    ∃ i : GoInterfaceOk, ⌜a = GoInterface.ok i⌝ ∗
      schema.actionDoes tx i Tok (fun rev err => iprop(⌜err = GoInterface.nil⌝ ∗ Tok ∗ ∃ r, ⌜rev = GoInterface.ok r⌝)) := by
  iintro ⟨#Hpkg, #Ha, #Hr, #Hp, #Hd⟩
  iunfold svAct at Ha
  icases Ha with ⟨%b, %k, #Hb, #Hk, Ha⟩
  -- the read of the key, its values forgotten
  ihave #Hrd : □ schema.rangeDoes tx b k Tok (fun _ => Tok) $$ []
  · iintro !>
    unfold schema.rangeDoes
    iintro !> %Φ HT HΦ
    iunfold schema.svRangeSpecIn at Hr
    iapply Hr $$ %b %k %Φ Hb Hk HT
    iintro %ks %vs ⟨#Hv, HT⟩
    iapply HΦ
    iunfold schema.svValsIn at Hv
    icases Hv with ⟨%ss, #Hss, -⟩
    iexists ss
    iframe Hss HT
  icases Ha with (⟨%e, #He, %ha⟩ | %ha)
  · iexists _
    isplitr
    · ipureintro; exact ha
    unfold schema.actionDoes
    iintro %Φ !> HT HΦ
    wp_apply (hSet (setKeyAction.mk b k e) tx Tok (fun _ => Tok) (fun _ => Tok)) $$ [$HT] as %r ⟨%ss, -, HT⟩
    · iframe Hrd
      iintro !> %ss
      unfold schema.putDoes
      iintro %Φ' !> ⟨HT, Hrc⟩ HΦ'
      iunfold schema.svPutSpec at Hp
      wp_apply Hp $$ %b %k %e %([] : GoString) %hV [$HT $Hrc] as HT
      · iframe Hb Hk He
      iapply HΦ' $$ HT
    iapply HΦ
    (try dsimp only)
    iframe HT
    isplitr
    · ipureintro; rfl
    · iexists r; ipureintro; rfl
  · iexists _
    isplitr
    · ipureintro; exact ha
    unfold schema.actionDoes
    iintro %Φ !> HT HΦ
    wp_apply (hDel (deleteKeyAction.mk b k) tx Tok (fun _ => Tok) (fun _ => Tok)) $$ [$HT] as %r ⟨%ss, -, HT⟩
    · iframe Hrd
      iintro !> %ss
      unfold schema.deleteDoes
      iintro %Φ' !> ⟨HT, Hrc⟩ HΦ'
      iunfold schema.svDeleteSpec at Hd
      wp_apply Hd $$ %b %k [$HT $Hrc] as HT
      · iframe Hb Hk
      iapply HΦ' $$ HT
    iapply HΦ
    (try dsimp only)
    iframe HT
    isplitr
    · ipureintro; rfl
    · iexists r; ipureintro; rfl

/-- A slice of `svAct`s holds no `nil`. -/
private theorem svActs_ok (acts : List GoInterface) :
    (□ ∀ a : GoInterface, ⌜a ∈ acts⌝ -∗ svAct a) ⊢ (⌜∃ is : List GoInterfaceOk, acts = is.map GoInterface.ok⌝ : IProp GF) := by
  induction acts with
  | nil => iintro -; ipureintro; exact ⟨[], rfl⟩
  | cons a l ih =>
    iintro #H
    ihave %hl : ⌜∃ is : List GoInterfaceOk, l = is.map GoInterface.ok⌝ $$ []
    · iapply ih
      iintro !> %x %hx
      iapply H $$ %x %(List.mem_cons_of_mem _ hx)
    ihave #Ha := H $$ %a %(List.mem_cons_self)
    iunfold svAct at Ha
    icases Ha with ⟨%b, %k, -, -, (⟨%e, -, %ha⟩ | %ha)⟩
    · ipureintro; obtain ⟨is, rfl⟩ := hl; exact ⟨_ :: is, by rw [ha]; rfl⟩
    · ipureintro; obtain ⟨is, rfl⟩ := hl; exact ⟨_ :: is, by rw [ha]; rfl⟩

theorem schema.migrationStep.unsafeExecute.wp_proof
    (hAll : schema.ActionList.unsafeExecute.spec (GF := GF) (hG := hG))
    (hSet : schema.setKeyAction.unsafeDo.spec (GF := GF) (hG := hG))
    (hDel : schema.deleteKeyAction.unsafeDo.spec (GF := GF) (hG := hG))
    (hUS : schema.UnsafeSetStorageVersion.spec (GF := GF) (hG := hG))
    (hLT : semver.Version.LessThan.spec (GF := GF) (hG := hG)) :
    schema.migrationStep.unsafeExecute.spec (GF := GF) (hG := hG) := by
  intro lg tx st SV Tok
  wp_start as ⟨#Hst, #Hr, #Hp, #Hd, HT⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨-, ⟨%o6, #Hv6⟩, -⟩
  iunfold schema.migStepOk at Hst
  icases Hst with ⟨⟨%ma, %mi, %o, %htgt⟩, %acts, #Hacts, #Hsv⟩
  ihave %his := svActs_ok acts $$ Hsv
  obtain ⟨is, rfl⟩ := his
  wp_auto
  wp_apply (hAll lg tx st.actions' DFrac.discard is (fun _ => Tok) (fun _ _ => iprop(True)) (fun _ => False)) $$ [$HT] as %err ⟨-, Hres⟩
  · iframe Hacts
    iintro !> %i %a %ha
    ihave #Hsa := Hsv $$ %(GoInterface.ok a) %(List.mem_map_of_mem (List.mem_of_getElem? ha))
    ihave #Hx := svAct_does hSet hDel tx SV (fun s => s = [] ∨ s = semver.render st.target') Tok (Or.inl rfl) (GoInterface.ok a) $$ [$Hpkg $Hsa $Hr $Hp $Hd]
    icases Hx with ⟨%a', %haa, #Hdo⟩
    cases haa
    iunfold schema.actionDoes at Hdo
    unfold schema.actionDoes
    iintro %Φ' !> HT HΦ'
    wp_apply Hdo $$ HT as %rev %err ⟨%he, HT, %r, %hr⟩
    iapply HΦ'
    ileft
    iframe HT
    isplitr
    · ipureintro; exact he
    · iexists r; isplitl; · (ipureintro; exact hr)
      itrivial
  ihave Hres : ⌜err = GoInterface.nil⌝ ∗ Tok $$ [Hres]
  · icases Hres with (⟨%he, HT⟩ | ⟨%he, -⟩)
    · iframe HT; ipureintro; exact he
    · exact he.elim
  icases Hres with ⟨%he, HT⟩
  subst he
  have hw : ∀ s, s = semver.render (go_etcd_io.etcd.api.v3.version.verOf st.target'.major' st.target'.minor' go!"") →
      (s = [] ∨ s = semver.render st.target') := fun s hs => Or.inr (by rw [hs, htgt]; rfl)
  (try wp_auto)
  iStructNamed s
  wp_apply hLT $$ [$target $Hv6] as ⟨target, -⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ; iexact HT
  · (try wp_auto)
    wp_apply (hUS tx _ (DFrac.own 1) st.target' Tok) $$ [$target $HT] as ⟨target, HT⟩
    · iapply schema.svPutSpec_mono _ _ _ _ hw $$ Hp
    (try wp_auto)
    iapply HΦ; iexact HT

end proof

end EtcdGrove
end Perennial
