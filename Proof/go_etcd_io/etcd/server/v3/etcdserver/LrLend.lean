/-
**The lease-primary applier's resource, lent by the apply loop** (lease timing S5 stage B, #90, the claim tie's
ghost, piece 1, ledger 2026-12-07): `applyEntryNormal` lends `apply.Apply` the environment's lease-primary resource
`apply.lrOwn E` (the server's `srvLR`, `srvLpFix`): the claim and confirmation invariants and the lessor's facts
(`isServerM`'s fields and `srvGoResLp`'s `srvLeaseConfInv`), the apply thread's reader slot of `s.bemu` and thread
token (`srvGoResLp`) and the quarter of `E.γbe` its part of `s.be` holds (`srvBeOwnLent_frag`); and takes them back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName}

/-- **`apply.lrOwn E` lent from the apply loop's resources** at the server's current backend `d`, from the server's
lease fields (`srvFieldsAt`'s, `srvFieldsAtM`'s) and `srvLpFix`. -/
theorem srvLrOwn_lend_core (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (l : GoInterface) (id : w64)
    {γk : KVNames} {on : Bool} (hd : E.BkTie = srvBkTie d) (hfix : srvLpFix s γk E) :
    srvLeaseClaimInv s E.γcl γk ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk E.lg on l ∗
      srvMemberIDAddr s ↦□ id ∗ srvLeadInv s ⊢ srvGoResLp s γk E -∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗
      apply.lrOwn E ∗ (apply.lrOwn E -∗ srvGoResLp s γk E ∗
        dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d)) := by
  iintro ⟨#Hcl, #Hlp, #Hlok, #Hmid, #Hlead⟩ Hg Hq
  iunfold srvGoResLp at Hg
  icases Hg with ⟨Hgo, Hbm, #Hcf, #Hra⟩
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨Hwg, Htt⟩
  iunfold apply.lrOwn
  rw [hd]
  rw [hfix.lr]
  isplitl [Hbm Htt Hq]
  · iexists d
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    iunfold srvLR
    iframe Hbm Htt Hq
    iunfold srvLeaseFacts
    iexists l, id, on
    iframe Hcl Hcf Hlp Hlok Hmid Hlead
  · iintro ⟨%B, Htie, HLR⟩
    iunfold srvBkTie at Htie
    icases Htie with %HB
    subst HB
    iunfold srvLR at HLR
    icases HLR with ⟨-, Hbm, Htt, Hq⟩
    iframe Hq
    iunfold srvGoResLp
    iunfold srvGoRes
    iframe Hwg Htt Hbm Hcf Hra

/-- `srvLrOwn_lend_core` from `isServerM`, at any link `Lk` and batch-lock view resource `PrW` (I-L; the installed
writer's `writerLink`/`srvPr` too: only the fields are read). -/
theorem srvLrOwn_lend (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ srvGoResLp s ρ.kv E -∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗
      apply.lrOwn E ∗ (apply.lrOwn E -∗ srvGoResLp s ρ.kv E ∗
        dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d)) := by
  iintro #Hs
  iunfold isServerM at Hs
  icases Hs with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, #Hlp, #Hlok, -, -, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, #Hcl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfix⟩ := Henv
  iapply srvLrOwn_lend_core s E d v.lessor v.memberID hd hfix
  iframe Hcl Hlp Hlok Hmid; iapply leadCell_read s _ _ $$ Hlead

/-- `srvLrOwn_lend_core` from `isServer` (the mode off). -/
theorem srvLrOwn_lendOff (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    isServer s γ ci TM E ρ γr ⊢ srvGoResLp s ρ.kv E -∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗
      apply.lrOwn E ∗ (apply.lrOwn E -∗ srvGoResLp s ρ.kv E ∗
        dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d)) := by
  iintro #Hs
  iunfold isServer at Hs
  icases Hs with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAt at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, #Hlp, #Hlok, -, -, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, #Hcl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfix⟩ := Henv
  iapply srvLrOwn_lend_core s E d v.lessor v.memberID hd hfix
  iframe Hcl Hlp Hlok Hmid; iapply leadCell_read s _ _ $$ Hlead

/-- **The apply thread's pool of readers, reader token, link halves and quarter of `E.γbe`, lent from its part of
`s.be`** (`srvBeOwnLent_poolL` with `srvBeOwnLent_frag`'s quarter; the link halves, the lend flag's half and the unbumped
witness, are d6 round (B)'s). -/
theorem srvBeOwnLent_poolQ (s : Loc) (E : apply.AEnv GF) :
    srvBeOwnLent (GF := GF) s E lw ⊢ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeRO d ∗
      backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ lendRead lw false ∗ unbumpWit lw ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      (backend.bkRPool d.γB d.P d.be -∗ apply.bkRT d -∗ lendRead lw false -∗ unbumpWit lw -∗
        dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗ srvBeOwnLent s E lw) := by
  iintro H
  iunfold srvBeOwnLent at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, Hlh, Hub⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hro Hpl Hrt Hg Hlh Hub
  iintro Hpl Hrt Hlh Hub Hg
  iunfold srvBeOwnLent
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlh Hub
  ipureintro; exact Hd

end lend

end EtcdGrove
end Perennial
