/-
`SetFlagsFromEnv` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.SetFlagsFromEnv
public import Proof.flag.LookupReg
public import Spec.flag.FlagSet__Visit
public import Spec.flag.FlagSet__VisitAll
public import Spec.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv
public import Spec.go_etcd_io.etcd.pkg.v3.flags.setFlagFromEnv
public import Spec.go_etcd_io.etcd.pkg.v3.flags.verifyEnv

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.SetFlagsFromEnv.wp_proof
    (wp_Visit : flag.FlagSet.Visit.spec (GF := GF) (hG := hG))
    (wp_VisitAll : flag.FlagSet.VisitAll.spec (GF := GF) (hG := hG))
    (wp_FlagToEnv : flags.FlagToEnv.spec (GF := GF) (hG := hG))
    (wp_setFlagFromEnv : flags.setFlagFromEnv.spec (GF := GF) (hG := hG))
    (wp_verifyEnv : flags.verifyEnv.spec (GF := GF) (hG := hG)) :
    flags.SetFlagsFromEnv.spec (GF := GF) (hG := hG) := by
  intro _ _ _ env lg f pre st henv hb hn hunset
  wp_start as ⟨#Hlg, Hf⟩
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %ms Hms
  irename : (prefix_ptr ↦ pre : IProp GF) => Hpre
  wp_apply wp_Visit f st _ (fun done => iprop(∃ m : GMap GoString Bool, flag.ownFlagSet f st ∗ prefix_ptr ↦ pre ∗
      alreadySet_ptr ↦ ms ∗ ms ↦$ m ∗ ⌜∀ fl ∈ done, m !! flags.envName pre fl.Name' = some true⌝)) hb
    $$ [Hf Hpre alreadySet Hms] as %fls ⟨%hord, %m, Hf, Hpre, alreadySet, Hms, %hm⟩
  · iframe Hf
    isplitl
    · iintro Hf
      iexists ∅
      iframe
      ipureintro
      exact fun _ h => absurd h (by simp)
    · iintro !> %done %rest %fl %l %hord #Hl !> %Φ' ⟨%m, Hf, Hpre, alreadySet, Hms, %hm⟩ HΦ'
      have hfl : fl ∈ st.flags := (List.mem_filter.1 (hord.1.mem_iff.1 (by simp))).1
      iunfold flag.isFlagPtr at Hl
      iStructNamed Hl
      wp_auto
      wp_apply wp_FlagToEnv pre fl.Name' (hn fl hfl)
      wp_apply (wp_mapInsert go.string ms m (flags.envName pre fl.Name') true) $$ Hms as Hms
      iapply HΦ'
      iexists _
      iframe
      ipureintro
      intro g hg
      by_cases e : flags.envName pre fl.Name' = flags.envName pre g.Name'
      · rw [e, GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ e]
        rcases List.mem_append.1 hg with h | h
        · exact hm g h
        · exact absurd (by rw [List.mem_singleton.1 h]) e
  have hset : ∀ fl ∈ st.flags, (m !! flags.envName pre fl.Name').getD false = false →
      Fs.fsEnv (L := hG.goose_localGS) (flags.envName pre fl.Name') = [] := by
    intro fl hfl h
    refine hunset fl hfl fun hin => ?_
    rw [hm fl (hord.1.mem_iff.2 (List.mem_filter.2 ⟨hfl, decide_eq_true hin⟩))] at h
    exact absurd h (by decide)
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %mu Hmu
  wp_apply wp_VisitAll f st _ (fun _ => iprop(flag.ownFlagSet f st ∗ prefix_ptr ↦ pre ∗ lg_ptr ↦ lg ∗ fs_ptr ↦ f ∗
      alreadySet_ptr ↦ ms ∗ ms ↦$ m ∗ usedEnvKey_ptr ↦ mu ∗ err_ptr ↦ GoInterface.nil)) hb
    $$ [Hf Hpre lg fs alreadySet Hms usedEnvKey err] as %fls' ⟨-, Hf, Hpre, lg, fs, alreadySet, Hms, usedEnvKey, err⟩
  · iframe Hf
    isplitl
    · iintro Hf
      iframe
    · iintro !> %done %rest %fl %l %hord' #Hl !> %Φ' ⟨Hf, Hpre, lg, fs, alreadySet, Hms, usedEnvKey, err⟩ HΦ'
      have hfl : fl ∈ st.flags := hord'.1.mem_iff.1 (by simp)
      iunfold flag.isFlagPtr at Hl
      iStructNamed Hl
      wp_auto
      wp_apply wp_setFlagFromEnv lg _ pre fl.Name' mu ms m true (hn fl hfl) (hset fl hfl) $$ [Hms] as Hms
      · iframe Hms
      iapply HΦ'
      iframe
  wp_apply wp_verifyEnv env lg pre mu ms _ _ henv $$ [Hmu Hms] as ⟨Hmu, Hms⟩
  · iframe
    iexact Hlg
  wp_auto
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
