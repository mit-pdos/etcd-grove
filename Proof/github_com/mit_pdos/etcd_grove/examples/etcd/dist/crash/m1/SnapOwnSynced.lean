/- I-B, I-S, I-W. A local snapshot commits the current backend before
saving its WAL record. Its entry in the sync registry identifies the
receipt at the exact committed data. Recover the bound on the backend
cap here. Only the owner of the store can use that cap to raise the
generation floor under the take ceiling. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnLSnap

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Fs backend

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B. The registered sync receipt on a crash-mode backend. The mode
tag rules out the plain case. Only the destination receipt is timeless. -/
theorem bSynced_out (γ : BNames) (i : Ino) (gout : GName)
    (Out : backend.Data → IProp GF) (D : backend.Data) [Timeless (Out D)] (E : CoPset) :
    bModeTag γ (some i) ∗ bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗ bSynced γ D ⊢
      |={E}=> Out D := by
  iintro ⟨#Htag, #Hg, #Hsaved, Hsync⟩
  iunfold bSynced at Hsync
  icases Hsync with (#Hplain | ⟨%g, %Q, #Hg', #Hs', #HQ⟩)
  · ihave %h := bModeTag_agree γ (some i) none $$ [$Htag $Hplain]
    cases h
  ihave #Hagree := bModeGout_savedPred_agree γ g gout Q Out D $$ [$Hg' $Hs' $Hg $Hsaved]
  ihave Hlate : ▷ Out D $$ []
  · inext
    ihave ⟨Hto, -⟩ := internalEq_iff _ _ $$ Hagree
    iapply Hto $$ HQ
  imod Hlate with Hout
  imodintro
  iexact Hout

/-- I-B. Read the consistent index in the encoding used by the commit hook. -/
theorem metaIdx_of_metaIs {D : backend.Data} {k t : w64} (h : metaIs D (k, t)) : metaIdx D = k := by
  unfold metaIdx
  rw [h.1]
  unfold encMeta
  by_cases hk : k = W64 0
  · rw [ite_eq_left hk, hk]
  · rw [ite_eq_right hk]
    simp only
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- I-S, I-W. The sync used by SaveSnap covers its own index ai. Match
the backend via its actual tie and the tag from its stop channels. The
cap is backend-specific and may differ from the generation floor. -/
theorem srvKVSyncedAt_cap (E : apply.AEnv GF) (ai : w64) (d : mvcc.KBReal)
    (i : Ino) (cl : Cluster) (γA : ApplyNames) (γc gout : GName)
    (hbk : E.BkTie = srvBkTie d) (F : CoPset)
    -- (ledger "Amendment D1 item 6") the stop channels' batch-lock family: only their mode tag is read
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl) :
    srvKVSyncedAt E ai ∗ srvStopChansM (some i) cl γA d TMs ∗ bModeGout d.γB gout ∗
      savedPredOwn gout DFrac.discard (fun D => monoNatLbOwn (GF := GF) γc (uint.nat (metaIdx D))) ⊢
      |={F}=> monoNatLbOwn γc (uint.nat ai) := by
  iintro ⟨Hsync, Hstop, #Hg, #Hsaved⟩
  iunfold srvKVSyncedAt at Hsync
  icases Hsync with ⟨%b, %D, %k, %t, %hs, #HD⟩
  have he := srvBkTie_inj b d (hs.1.symm.trans hbk)
  subst b
  iunfold srvStopChansM at Hstop
  icases Hstop with ⟨%_, %_, -, -, Hch, -⟩
  iunfold isStopChansM at Hch
  icases Hch with ⟨%sc, %dc, %γs, %γd, Hch⟩
  iunfold isStopChansAtM at Hch
  icases Hch with ⟨-, -, -, -, -, #Htag⟩
  imod bSynced_out d.γB i gout (fun D => monoNatLbOwn (GF := GF) γc (uint.nat (metaIdx D))) D F
    $$ [$Htag $Hg $Hsaved $HD] with #Hlb
  imodintro
  iapply monoNatLbOwn_le (uint.nat ai) (by
    rw [metaIdx_of_metaIs hs.2.1]
    have := uint_nat_eq k
    have := uint_nat_eq ai
    omega) $$ Hlb

/-- I-B. The same sync read with a retirable backend. -/
theorem srvKVSyncedAt_live (E : apply.AEnv GF) (ai : w64) (d : mvcc.KBReal)
    (i : Ino) (cl : Cluster) (γA : ApplyNames) (ρ γc gout : GName)
    (hbk : E.BkTie = srvBkTie d) (F : CoPset)
    -- (ledger "Amendment D1 item 6") as `srvKVSyncedAt_cap`'s
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvKVSyncedAt E ai ∗ srvStopChansM (some i) cl γA d TMs TMh ∗ bModeGout d.γB gout ∗
      savedPredOwn gout DFrac.discard (fun D => iprop(srvRetired (GF := GF) ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) ⊢
      |={F}=> (srvRetired ρ ∨ monoNatLbOwn γc (uint.nat ai)) := by
  iintro ⟨Hsync, Hstop, #Hg, #Hsaved⟩
  iunfold srvKVSyncedAt at Hsync
  icases Hsync with ⟨%b, %D, %k, %t, %hs, #HD⟩
  have he := srvBkTie_inj b d (hs.1.symm.trans hbk)
  subst b
  iunfold srvStopChansM at Hstop
  icases Hstop with ⟨%Pr, %Hk, -, -, Hch, -⟩
  iunfold isStopChansM at Hch
  icases Hch with ⟨%sc, %dc, %γs, %γd, Hch⟩
  iunfold isStopChansAtM at Hch
  icases Hch with ⟨-, -, -, -, -, #Htag⟩
  imod bSynced_out d.γB i gout (fun D => iprop(srvRetired (GF := GF) ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) D F
    $$ [$Htag $Hg $Hsaved $HD] with Hout
  imodintro
  icases Hout with (#Hr | #Hlb)
  · ileft; iexact Hr
  iright
  iapply monoNatLbOwn_le (uint.nat ai) (by
    rw [metaIdx_of_metaIs hs.2.1]
    have := uint_nat_eq k
    have := uint_nat_eq ai
    omega) $$ Hlb

end Perennial.EtcdGrove.etcd_dist.Skel
