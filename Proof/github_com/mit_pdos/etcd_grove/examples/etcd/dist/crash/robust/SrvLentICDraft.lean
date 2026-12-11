/- Lean-first (no Rocq counterpart).

**SCRATCH (not for landing; the lead's request 2026-12-11): the draft fix of aasnap's `srvLentIC.law`** (false as
stated, `notes/hsc-laws.md`'s row): the client's certificate law at the member's OWN lock, with its payload
`kbRunK γrun κ` and certificate `kbIC κ`. The lock's `metaTMR` carries the member's row `Ir` and, at its `Q`, the
authority of the key's stored-index lower bound `κ.q` (`kbIcLaw_floor`'s form, d6 4a′).

What is proved here (the payload's side, against the draft):
* `kbRunK_lbq`: the payload holds the stored-index lower bound at its committed data (free at index 0);
* `kbRunK_phase`: the phase mark at least 1, or both data pre-images (phase 0);
* `kbRunK_shotPh`: with the shot side `kbRunShot γrun` (wal.Create's end), the phase moves 0 → 1 (pre-images are boot
  data), giving the mark's lower bound at 1;
* `srvLentICk_of`: the law at `kbIC κ` from the lock's two hypotheses below and `kbIcLaw_floor`.

What is NOT proved (hypotheses of `srvLentICk_of`; the lock's side, d6 a3 `kbIcLaw_srvICF` and (2b)):
* `hSrc`: at the member's lock, every committed `S` is a pre-image, boot data, or an image at the key's raft and
  request names, and the commit keeps liveness;
* `hShot`: at a non-pre-image `S`, the shot side is available for an update (its source: the member invariant's
  `KBshot`, the row's `inv memberN`; Go: `CreateMetaBucket` (bootstrap.go:266) is the only commit before `wal.Create`
  (bootstrap.go:717, via bootstrapStorage :201), `Finalize`'s `SetBackend` (:512) after it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.KBnoneWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section draft
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

instance kbArm_persistent (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc : Data) :
    Persistent (kbArm (GF := GF) γc c p Dl Dc) := by
  unfold kbArm; infer_instance

/-- **The draft lock**: the member's batch lock at its row `Ir`, with the key's stored-index authority at `metaTMR`'s
`Q`. -/
abbrev p15Lock (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir : IProp GF)
    (κ : SrvCKey) : IProp GF :=
  batchLockInv γA' (metaTMR cl π γB P Ir (fun a => monoNatAuthOwn κ.q 1 (uint.nat a)))

/-- **What the member's lock says of a committed `S`** (draft; the lock's side): a pre-image, boot data, or an image
at the key's names. -/
def kbSrc (κ : SrvCKey) (S : Data) : IProp GF :=
  iprop(⌜bkPreImage S⌝ ∨ ⌜bkBootData S⌝ ∨ □ bkImgAny (srvCKeyγ κ) κ.2.1 S)

instance kbSrc_persistent (κ : SrvCKey) (S : Data) : Persistent (kbSrc (GF := GF) κ S) := by
  unfold kbSrc; infer_instance

theorem kbIdx_eq0 {D : Data} (h : uint.nat (metaIdxOf D) = 0) : bkBootData D := by
  unfold bkBootData; word

/-- The payload holds the stored-index lower bound at its committed data (at index 0, made). -/
theorem kbRunK_lbq (γrun : GName) (c : SrvCKey) (Dl Dn : Data) :
    kbRunK (GF := GF) γrun c Dl Dn ⊢ |==> (kbRunK γrun c Dl Dn ∗ monoNatLbOwn c.q (uint.nat (metaIdxOf Dn))) := by
  unfold kbRunK
  iintro ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, #HA⟩
  ihave Hlb : iprop(|==> monoNatLbOwn c.q (uint.nat (metaIdxOf Dn))) $$ []
  · iunfold kbArm at HA
    icases HA with (%h0 | ⟨-, (%h1 | ⟨-, -, #Hc⟩)⟩)
    · rw [kbIdx0_pre h0.2.2.1]; iapply monoNatLbOwn_0
    · rw [kbIdx0_boot h1.2.2.1]; iapply monoNatLbOwn_0
    · iunfold kbBorn at Hc
      icases Hc with ⟨-, #Hq⟩
      imodintro; iexact Hq
  imod Hlb with #Hlb
  imodintro
  iframe Hlb
  iexists γc, p, pf
  iframe Hp Hph Hpf HA
  ipureintro; exact hpf

/-- The phase mark at least 1, or both data pre-images (phase 0). -/
theorem kbRunK_phase (γrun : GName) (c : SrvCKey) (Dl Dn : Data) :
    kbRunK (GF := GF) γrun c Dl Dn ⊢
      |==> (kbRunK γrun c Dl Dn ∗ (monoNatLbOwn c.ph 1 ∨ ⌜bkPreImage Dl ∧ bkPreImage Dn⌝)) := by
  unfold kbRunK
  iintro ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, #HA⟩
  imod mono_nat_own_update (γ := c.ph) p (Nat.le_refl p) $$ Hph with ⟨Hph, #Hlb⟩
  imodintro
  isplitl [Hp Hph Hpf]
  · iexists γc, p, pf
    iframe Hp Hph Hpf HA
    ipureintro; exact hpf
  iunfold kbArm at HA
  icases HA with (%h0 | ⟨-, (%h1 | ⟨⟨%h2, -⟩, -, -⟩)⟩)
  · iright; ipureintro; exact ⟨h0.2.1, h0.2.2.1⟩
  · ileft; iapply (monoNatLbOwn_le (γ := c.ph) (n := p) 1 (by rw [h1.1]; exact Nat.le_refl _)); iexact Hlb
  · ileft; iapply (monoNatLbOwn_le (γ := c.ph) (n := p) 1 (by rw [h2]; omega)); iexact Hlb

/-- **The phase's move at the shot** (draft; the M5 open item "the member's `kbIcLaw` mints `monoNatLbOwn γph 1`"):
the shot side, at the pin's run, lets a phase-0 payload (pre-images, so boot data) move to phase 1. -/
theorem kbRunK_shotPh (γrun : GName) (c : SrvCKey) (Dl Dn : Data) :
    kbRunK (GF := GF) γrun c Dl Dn ∗ kbRunShot γrun ⊢
      |==> (kbRunK γrun c Dl Dn ∗ kbRunShot γrun ∗ monoNatLbOwn c.ph 1) := by
  unfold kbRunK kbRunShot
  iintro ⟨⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, #HA⟩, ⟨%γc', %key, Hp', #Hk⟩⟩
  icombine Hp Hp' gives %he
  obtain ⟨-, he⟩ := he
  subst he
  iunfold kbArm at HA
  icases HA with (%h0 | ⟨#Hs, #Har⟩)
  · obtain ⟨rfl, hl, hn, hlv⟩ := h0
    imod mono_nat_own_update (γ := c.ph) 1 (by omega) $$ Hph with ⟨Hph, #Hlb⟩
    imodintro
    iframe Hlb
    isplitl [Hp Hph Hpf]
    · iexists γc, 1, pf
      iframe Hp Hph Hpf
      isplitr
      · ipureintro; exact hpf
      iunfold kbArm
      iright
      isplitr
      · iexists key; iexact Hk
      ileft
      ipureintro; exact ⟨rfl, kbBoot_of_pre hl, kbBoot_of_pre hn, hlv⟩
    · iexists γc, key; iframe Hp' Hk
  · imod mono_nat_own_update (γ := c.ph) p (Nat.le_refl p) $$ Hph with ⟨Hph, #Hlb⟩
    ihave %hp1 : ⌜1 ≤ p⌝ $$ [Har]
    · icases Har with (%h1 | ⟨⟨%h2, -⟩, -, -⟩)
      · ipureintro; rw [h1.1]; exact Nat.le_refl _
      · ipureintro; rw [h2]; omega
    ihave #Hlb1 := monoNatLbOwn_le 1 hp1 $$ Hlb
    imodintro
    iframe Hlb1
    isplitl [Hp Hph Hpf Har]
    · iexists γc, p, pf
      iframe Hp Hph Hpf
      isplitr
      · ipureintro; exact hpf
      iunfold kbArm
      iright
      iframe Hs Har
    · iexists γc, key; iframe Hp' Hk

/-- **The draft law's proof, the payload's side**: at the member's lock `p15Lock … Ir κ`, the client's certificate law
at the payload `kbRunK γrun κ` and `kbIC κ`, from the lock's source facts (`hSrc`, d6 a3/(2b): NOT proved) and the shot
at a non-pre-image commit (`hShot`: NOT proved), with the floor half `kbIcLaw_floor` (proved, d6). -/
theorem srvLentICk_of (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P)
    (W Ir : IProp GF) (κ : SrvCKey) (γrun : GName)
    (hSrc : ⊢ kbIcLaw γB P W (p15Lock cl γA' π γB P Ir κ) (kbRunK γrun κ)
      (fun Dn S => iprop(kbSrc κ S ∗ ⌜Robust.dbLive Dn → Robust.dbLive S⌝)))
    (hShot : ⊢ □ ∀ (S : Data) (X : VData), obsInX γB P W (p15Lock cl γA' π γB P Ir κ) S X -∗ ⌜¬ bkPreImage S⌝ -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> (obsInX γB P W (p15Lock cl γA' π γB P Ir κ) S X ∗
        ∀ Q : IProp GF, (kbRunShot γrun ==∗ kbRunShot γrun ∗ Q) -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> Q)) :
    ⊢ kbIcLaw γB P W (p15Lock cl γA' π γB P Ir κ) (kbRunK γrun κ) (kbIC κ) := by
  have hF := crashK.kbIcLaw_floor cl γA' π γB P hP W Ir κ.q
    (fun Dl Dn => iprop(kbRunK γrun κ Dl Dn ∗ monoNatLbOwn κ.q (uint.nat (metaIdxOf Dn))))
    (fun Dl Dn => by iintro ⟨HK, #Hq⟩; iframe HK Hq)
  unfold kbIcLaw at hSrc hF
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  imod hSrc $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #⟨#Hsrc, %hlv⟩⟩
  imod kbRunK_lbq γrun κ Dl Dn $$ HK with ⟨HK, #Hq⟩
  imod hF $$ %Dl %Dn %S %X [HK] Ho with ⟨⟨HK, -⟩, Ho, #⟨%hidx, #HqS⟩⟩
  · dsimp only; iframe HK Hq
  imod kbRunK_phase γrun κ Dl Dn $$ HK with ⟨HK, #Hph⟩
  by_cases hpre : bkPreImage S
  · -- a pre-image commit: arm 1 at phase 0, arm 2 (both boot data, by the floor) past it
    have hS0 : uint.nat (metaIdxOf S) = 0 := by rw [bkPreImage_metaIdxOf hpre]; rfl
    have hDn : bkBootData Dn := kbIdx_eq0 (by omega)
    imodintro
    iframe HK Ho
    iintro !>
    iunfold kbIC
    icases Hph with (#Hph | %hpp)
    · iright; ileft; iframe Hph; ipureintro; exact ⟨hDn, kbBoot_of_pre hpre, hlv⟩
    · ileft; ipureintro; exact ⟨hpp.2, hpre, hlv⟩
  -- a non-pre-image commit: the phase mark at least 1 (from the payload, or moved at the shot)
  imod hShot $$ %S %X Ho %hpre with ⟨Ho, Huse⟩
  imod Huse $$ %(iprop(kbRunK γrun κ Dl Dn ∗ monoNatLbOwn κ.ph 1)) [HK] with ⟨HK, #Hph1⟩
  · iintro Hs
    imod kbRunK_shotPh γrun κ Dl Dn $$ [HK Hs] with ⟨HK, Hs, #Hl⟩
    · iframe HK Hs
    imodintro
    iframe Hs HK Hl
  imodintro
  iframe HK Ho
  iintro !>
  iunfold kbIC
  iunfold kbSrc at Hsrc
  icases Hsrc with (%h | %hb | #Himg)
  · exact absurd h hpre
  · have hS0 : uint.nat (metaIdxOf S) = 0 := by
      have : metaIdxOf S = W64 0 := hb
      rw [this]; rfl
    iright; ileft; iframe Hph1; ipureintro; exact ⟨kbIdx_eq0 (by omega), hb, hlv⟩
  · iright; iright; iframe Hph1
    iunfold srvICKc
    iframe Himg HqS
    ipureintro; exact ⟨hidx, hlv⟩

end draft

end bkImage
end EtcdGrove
end Perennial
