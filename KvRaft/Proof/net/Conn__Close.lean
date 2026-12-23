-- The copy for the part `KvRaft/` of `Net/Proof/net/Conn__Close.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The proofs of `Net/Spec/net/EmbeddedConn__Close.lean` and `Net/Spec/net/Conn__Close.lean`: `conn.Close.impl`
over the model's `netFD`, whose extension operation takes the caller's update; and `*TCPConn`'s
promoted `Close`, which calls it. One module, since the second is derived from the first (a proof
module imports no other: CLAUDE.md, "Import tiers").
-/
module

public import KvRaft.Spec.net.Conn__Close
public import KvRaft.Spec.net.EmbeddedConn__Close
public import KvRaft.Proof.net.OpErrorMsg

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]
variable [go.BasicIntoValInj]

/-- `conn`'s own `Close`: `conn.Close.impl` over the model's `netFD`. -/
theorem conn.Close.wp_proof : conn.Close.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra Q
  unfold connAt connFd
  wp_start as ⟨⟨%nw, %Hnw, ⟨%fd, #Ht, #Hfd⟩, #Hla, #Hra, #Hat⟩, HAU⟩
  ihave ⟨%v, %hv, #Hv⟩ := fdAt_elim _ _ _ _ _ $$ Hfd
  obtain ⟨-, rfl, rfl, rfl⟩ := hv
  ihave %Hfdn := typedPointsto_not_null _ _ _ $$ Hv
  ihave #Ht2 := Ht
  iStructNamed Ht2
  iStructNamed Hv
  wp_auto
  wp_apply conn.ok.wp_proofNonnil _ fd Hfdn $$ conn
  iStructNamed conn
  wp_auto
  wp_apply wp_fd_Close fd cn s a _ _ _ Q $$ Hfd Hat HAU as %res %e HQ #He
  rcases res with _ | k
  · unfold resKind; icases He with %he; subst he
    wp_auto
    iapply HΦ
    iexists none; iframe HQ
    unfold resErr; ipureintro; rfl
  · rw [show resKind (GF := GF) (some k) none (· = go!"close") e =
      kindErr k none (· = go!"close") e from rfl]
    ihave %hne := kindErr_ne_nil k none _ e (fun _ h => by cases h) $$ He
    obtain ⟨ie, rfl⟩ : ∃ ie, e = GoInterface.ok ie := by
      cases e with | ok ie => exact ⟨ie, rfl⟩ | nil => exact absurd rfl hne
    wp_auto
    wp_alloc pe as Hpe
    ipersist Hpe
    wp_auto
    iapply HΦ
    iexists some k
    iframe HQ
    iapply resErr_intro Hnw
      (by first | exact edTyped_none | (intro x h; cases h; exact ⟨_, rfl⟩)) $$ Hpe He
    all_goals first | iapply addrOrNil_nil | (iapply addrOrNil_addr; iassumption)

/-- `*TCPConn`'s: the call of its `conn`'s. -/
theorem Conn.Close.wp_proof : Conn.Close.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra Q
  iintro %Φ H HΦ
  wp_method_call
  wp_pures
  iapply conn.Close.wp_proof t cn s a la ra Q $$ H
  inext
  iexact HΦ

end proof

end net
end Perennial
