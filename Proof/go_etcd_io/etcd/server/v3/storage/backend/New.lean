/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/New.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.New
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedNewSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.New.wp_proof
    (hNB : backend.newBackend.spec (GF := GF) (hG := hG)) :
    backend.New.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply (hNB cfg P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Hmk Htok] as %r Hr
  · iframe
    iframe #
    ipureintro; exact HP
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, #Hhka, #Hbf, Htok, Hout⟩ | %Hpan)
  · subst Hr
    wp_auto
    iapply HΦ
    ileft
    iexists b, γ, i0
    iframe Hp Hhka Hbf Htok Hout
    ipureintro; rfl
  · obtain ⟨Hno, pv, rfl⟩ := Hpan
    wp_auto
    iapply HΦ
    iright
    ipureintro; exact ⟨Hno, _, rfl⟩

/-- (I-B, W06) Proof of `backend.New.specIn` preserving idle `rbOwnIn`. -/
theorem backend.New.wp_proofIn
    (hNB : backend.newBackend.specIn (GF := GF) (hG := hG)) :
    backend.New.specIn (GF := GF) (hG := hG) := by
  intro _ _ cfg P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply (hNB cfg P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Hmk Htok] as %r Hr
  · iframe
    iframe #
    ipureintro; exact HP
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, #Hhka, #Hbf, Htok, Hout⟩ | %Hpan)
  · subst Hr
    wp_auto
    iapply HΦ
    ileft
    iexists b, γ, i0
    iframe Hp Hhka Hbf Htok Hout
    ipureintro; rfl
  · obtain ⟨Hno, pv, rfl⟩ := Hpan
    wp_auto
    iapply HΦ
    iright
    ipureintro; exact ⟨Hno, _, rfl⟩


/-- Guarded twin of `backend.New.wp_proofIn` returning `newPostKMGIn G`. -/
theorem backend.New.wp_proofInG
    (hNB : backend.newBackend.specInG (GF := GF) (hG := hG)) :
    backend.New.specInG (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk K md Qc Qo Pr Hk
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply (hNB G cfg P D W Pk K md Qc Qo Pr Hk) $$ [Hfile Hmk Htok] as %r Hr
  · iframe
    iframe #
    ipureintro; exact HP
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, #Hhka, #Hbf, Htok, Hout⟩ | %Hpan)
  · subst Hr
    wp_auto
    iapply HΦ
    ileft
    iexists b, γ, i0
    iframe Hp Hhka Hbf Htok Hout
    ipureintro; rfl
  · obtain ⟨Hno, pv, rfl⟩ := Hpan
    wp_auto
    iapply HΦ
    iright
    ipureintro; exact ⟨Hno, _, rfl⟩

/-- Forward the held hook resource through the public backend constructor. -/
theorem backend.New.wp_proofInGH
    (hNB : backend.newBackend.specInGH (GF := GF) (hG := hG)) :
    backend.New.specInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply (hNB G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel) $$ [Hfile Hmk Htok] as %r Hr
  · iframe
    iframe #
    ipureintro; exact HP
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, #Hhka, #Hbf, Htok, Hout⟩ | %Hpan)
  · subst Hr
    wp_auto
    iapply HΦ
    ileft
    iexists b, γ, i0
    iframe Hp Hhka Hbf Htok Hout
    ipureintro; rfl
  · obtain ⟨Hno, pv, rfl⟩ := Hpan
    wp_auto
    iapply HΦ
    iright
    ipureintro; exact ⟨Hno, _, rfl⟩

/-- Forward the allocation result along the success branch. -/
theorem backend.New.wp_proofInGHWith
    (hNB : backend.newBackend.specInGHWith (GF := GF) (hG := hG)) :
    backend.New.specInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 handoff
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  wp_auto
  wp_apply (hNB G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel K0
    (fun i0 γ => kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ))
    (fun i0 γ => handoff i0 γ cfg.Path')) $$ [Hfile Hmk Htok] as %r Hr
  · iframe
    iframe #
    ipureintro; exact HP
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, #Hhka, #Hbf, Htok, Hout⟩ | %Hpan)
  · subst Hr
    wp_auto
    iapply HΦ
    ileft
    iexists b, γ, i0
    iframe Hp Hhka Hbf Htok Hout
    ipureintro; rfl
  · obtain ⟨Hno, pv, rfl⟩ := Hpan
    wp_auto
    iapply HΦ
    iright
    ipureintro; exact ⟨Hno, _, rfl⟩

end proof

end EtcdGrove
end Perennial
