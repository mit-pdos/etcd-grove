/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Version.lean`.
Lean-first (no Rocq counterpart); prove-ps2-bootstage1, 2026-11-23 (#34 stage 1): under the
cluster's mutex, the version slot (`rcVerSlot`): nil at `false`, or a read-only version at `true`,
whose rendering `MustParse` reads back (AR-8, 2026-12-02: the slot a ghost variable, the apply thread's
share lent or not).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Spec.github_com.Masterminds.semver.v3.Version__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.RaftCluster.Version.wp_proof
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Version.spec (GF := GF) (hG := hG) := by
  intro c h
  wp_start as ⟨#Hrc0, Htok⟩
  -- (AR-8) the lock at the lent share's name (any, if none is lent), and the share against the slot
  ihave Hsel : (∃ (γcv : GName) (U : w64 → Option (List GoString)), membership.isRaftClusterV c γcv U ∗
      (∀ b' : Bool, membership.rcVerSh γcv b' -∗
        membership.rcVerSh γcv b' ∗ membership.rcVerTok c h ∗
          ⌜∀ (γ : GName) (b : Bool), h = some (γ, b) → b' = b⌝) : IProp GF) $$ [Htok]
  · rcases h with _ | ⟨γ, b⟩
    · iunfold membership.isRaftCluster at Hrc0
      iunfold membership.isRaftClusterU at Hrc0
      icases Hrc0 with ⟨%U, %γcv, #HrcV⟩
      iexists γcv, U
      isplitr
      · iexact HrcV
      iintro %b' Ha
      isplitl [Ha]
      · iexact Ha
      isplitl [Htok]
      · iexact Htok
      ipureintro
      intro γ b hh
      cases hh
    · ihave Htok' : membership.rcVerAppAt (GF := GF) c γ b $$ [Htok]
      · rw [← membership.rcVerTok_some]; iexact Htok
      iunfold membership.rcVerAppAt at Htok'
      icases Htok' with ⟨⟨%U, #HrcV⟩, Hhalf⟩
      iexists γ, U
      isplitr
      · iexact HrcV
      iintro %b' Ha
      ihave %Hbb := membership.rcVerSh_agree γ b' b $$ Ha Hhalf
      isplitl [Ha]
      · iexact Ha
      isplitl [Hhalf]
      · rw [membership.rcVerTok_some]
        iunfold membership.rcVerAppAt
        iframe Hhalf; iexists U; iexact HrcV
      ipureintro
      intro γ' b'' hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh)
      exact Hbb
  icases Hsel with ⟨%γcv, %U, #HrcV, Hag⟩
  ihave #HrcV0 := HrcV
  iunfold membership.isRaftClusterV at HrcV
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hpsem : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_method_call
  wp_call
  icases HrcV with ⟨%γHrcV, #HrcV⟩
  wp_apply sync.Mutex.wp_Lock $$ [$HrcV] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%mm, %mem, Hmem, %Hsz, %Hv, #Hloc, %rp, Hrf, Hrm, Hslot, Hdg⟩
  iunfold membership.rcVerSlot at Hslot
  icases Hslot with ⟨%vp, %b', Hvp, Ha, Hcase⟩
  ihave ⟨Ha, Htok, %Hbb⟩ := Hag $$ %b' Ha
  wp_auto
  wp_if_destruct
  · -- nil: the version is not known
    icases Hcase with (%Hn | ⟨%Hn1, %x, #Hx, %Hxv⟩)
    rotate_left
    · iexfalso
      ihave %Hnn := typedPointsto_not_null _ x DFrac.discard $$ Hx
      exact absurd rfl Hnn
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$HrcV $Hlocked Hmem Hrf Hrm Hvp Ha Hdg]
    · inext
      iunfold membership.rcLockInv
      iexists mm, mem
      iframe Hmem Hloc
      isplitr
      · ipureintro; exact Hsz
      isplitr
      · ipureintro; exact Hv
      iexists rp
      iframe Hrf Hrm Hdg
      iunfold membership.rcVerSlot
      iexists null, b'
      iframe Hvp Ha
      ileft; ipureintro; exact ⟨rfl, Hn.2⟩
    (try wp_auto)
    iapply HΦ
    isplitr
    · ileft; ipureintro; rfl
    isplitl [Htok]
    · iexact Htok
    isplitr
    · ipureintro
      intro γ b hh
      rw [← Hbb γ b hh, Hn.2]
      simp
    iunfold membership.verKept
    ileft; ipureintro; rfl
  · icases Hcase with (%Hn | ⟨%Hn1, %x, #Hx, %Hxv⟩)
    · exact absurd Hn.1 Hif
    wp_apply hVS vp DFrac.discard x $$ [] as -
    · iframe #
    wp_apply hMP as %r Hr
    icases Hr with (⟨%v, %y, %Hv, #Hy, %Hyp⟩ | %Hbad)
    rotate_left
    · exact absurd Hxv.valid (apply.not_semverValid_of_parse Hbad.1)
    obtain ⟨rfl, Hvnn⟩ := Hv
    -- a set version stays set: the share is persistent
    subst Hn1
    icases Ha with #Hsh
    wp_auto
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$HrcV $Hlocked Hmem Hrf Hrm Hvp Hdg]
    · inext
      iunfold membership.rcLockInv
      iexists mm, mem
      iframe Hmem Hloc
      isplitr
      · ipureintro; exact Hsz
      isplitr
      · ipureintro; exact Hv
      iexists rp
      iframe Hrf Hrm Hdg
      iunfold membership.rcVerSlot
      iexists vp, true
      iframe Hvp Hsh
      iright
      isplitr
      · ipureintro; rfl
      iexists x
      iframe Hx
      ipureintro; exact Hxv
    (try wp_auto)
    iapply HΦ
    isplitr
    · iright
      isplitr
      · ipureintro; exact Hvnn
      iexists y; iframe Hy; ipureintro
      obtain ⟨y', Hy', Hmm⟩ := Hxv
      obtain rfl := Option.some.inj (Hy'.symm.trans Hyp)
      exact Hmm
    isplitl [Htok]
    · iexact Htok
    isplitr
    · ipureintro
      intro γ b hh
      rw [← Hbb γ b hh]
      simp [Hvnn]
    iunfold membership.verKept
    iright
    iexists γcv
    rw [membership.rcVerTok_some]
    imodintro
    iunfold membership.rcVerAppAt
    iframe Hsh
    iexists U; iexact HrcV0

end proof

end EtcdGrove
end Perennial
