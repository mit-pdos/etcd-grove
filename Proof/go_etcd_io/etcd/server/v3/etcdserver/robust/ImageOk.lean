/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, §4.3 of the coupling revision `/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md`;
branch `robust-scaffold-data/2026-12-09`, not for landing).** `imageOk_of_certs`: the pure relation between the WAL's
contents and the backend's data, **read at restart from the two components' certificates** (xv6iris's `pDurAt_tie`),
not maintained. It carries what the old `couple`'s `.saved` row (`snapRows`) and the member's image facts carried.

`imageOk` is today's restart rows, named, no new content: of `srvCrashImageAt` (`InvCrashImage.lean`), the backend's
image facts (`bkImg`: the committed prefix `A` through the stored index `i`, `imageRestAt`, `mvccImage`, `imageStOk`,
`bkTermRow`, `confAt`, `confRowW`), its stored index, and the snapshot row `snapRowB2` (the WAL's snapshot at or below
`i`, or above it with its `.snap.db` saved). `srvCIPair` is not among them: it is derived from `bkTermRow` at the
fresh registry (`bkTermRow_pair`, `crashImage_ofR`), so it stays where the registry is chosen.

The certificates: the WAL side's `walHistCertsK … (srvSnapSd γd γf) Hs n` (every crash prefix from the synced bound `n`
on reads as some `τ` with its snapshot record `sd`-durable, `walHistCertsK_snapCert`) and the data side's payload at a
crash outcome, `srvKB k D D` (`srvKB_at`). The proof is `bkImage.memberBackend_phase2`'s image part, at one generation
(the generation change is the component crash laws', not this lemma's).

**Findings** (in `robust/SCAFFOLD.md`):
- `imageOk` is not pure: `bkImg`'s `srvRLogLb` (a committed-log lower bound), `confAt`, `confRowW`, `mvccImage` and
  `snapRowB2`'s `snapSaved` are persistent ghost facts of the cluster and the member, not propositions about
  `(σ, D)`. The statement's `⌜imageOk (readsAs Hs') D⌝` becomes a persistent `imageOk … σ i A D m c`; its pure part
  (`imageOkP`) is what a pure reading can keep.
- The snapshot row needs the counter `c` (`γm`'s authority, the received-images removal counter) from the payload:
  `c ≤ idx D + 1` is a payload bound, not a certificate; it rides along in the output.
- `durCommitted cl S` is not used: the image facts need no raft state (`StorageHoldsHF S σ` is the WAL client's).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend bkImage
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The pure part of the image relation**: the backend's stored index is `i`, and the WAL's snapshot is at or below
it, or above it (a received snapshot, whose `.snap.db` the persistent part names). -/
def imageOkP (σ : StorContents) (i : w64) (D : backend.Data) : Prop :=
  metaIdxOf D = i ∧ (σ.b ≤ uint.nat i ∨ uint.nat i < σ.b)

/-- **The image relation at restart** (today's restart rows, named): the backend's image facts at index `i` of the
committed prefix `A` and membership `m` (`bkImg`), its stored index `i`, and the snapshot row (`snapRowB2`) at the
received-images counter `c`. -/
def imageOk (k : SrvKN GF) (dd : GoString) (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) (c : Nat) : IProp GF :=
  iprop(bkImg k.γ k.ρo i A D m ∗ ⌜metaIdxOf D = i⌝ ∗ snapRowB2 k.γ dd σ i k.γd c)

/-- **`imageOk` from the certificates, at a WAL read `σ`** (the core): the read's snapshot record `sd`-durable
(`walSnapDur`, what the WAL's certificates give of every crash prefix) and the data side's payload at the crash's
data `D` give the image relation, with the payload's authorities (the received-images counter at `c`, the persisted
index floor at most `i`) handed back. -/
theorem imageOk_of_snapDur (k : SrvKN GF) (dd : GoString) (σ : StorContents) (D : backend.Data)
    (hrf : walReadFacts σ) :
    ⊢ walSnapDur k.νk.sd σ -∗ srvKB k D D -∗
      ∃ (i : w64) (A : List EntryModel) (m : Membership) (c : Nat),
        imageOk k dd σ i A D m c ∗ monoNatAuthOwn k.γm 1 c ∗
        (∃ pf : Nat, monoNatAuthOwn k.γpf 1 pf ∗ ⌜pf ≤ uint.nat i⌝) := by
  iintro #Hsd HKB
  iunfold srvKB at HKB
  icases HKB with ⟨HP, ⟨%c, Hauth, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, -, ⟨%pf, Hpa, %hpf⟩⟩
  iunfold bkPayload at HP
  icases HP with ⟨-, #Himg⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i, %A, %m, #Hi⟩
  iunfold bkImg at Hi
  icases Hi with ⟨#Hlb, %hp, #Hmv, #Hrk, #Hconf, #Hrow⟩
  have hidx : metaIdxOf D = i := metaIdxOf_encMeta (bkImage.bkImgRest_ci hp.2.1)
  rw [hidx] at hc hf hpf
  -- the snapshot row (`snapRowB2`), as `memberBackend_phase2`'s
  ihave Hrow2 : iprop(monoNatAuthOwn (GF := GF) γf 1 f -∗ snapRowB2 k.γ dd σ i k.γd c) $$ []
  · iintro Hfa
    iunfold snapRowB2
    rcases hrf.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
    · ileft; ipureintro
      have : σ.b = 0 := by simp [StorContents.b, hb0]
      omega
    · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
      iunfold walSnapDur at Hsd
      icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
      · rw [hsn] at hn; cases hn
      rw [hsn] at hm'
      cases hm'
      rw [hsd]
      iunfold srvSnapSd at Hj
      icases Hj with (#Hsv | #Hlbf)
      · by_cases hbi : σ.b ≤ uint.nat i
        · ileft; ipureintro; omega
        · iright
          iexists ms.Index'
          isplitr; · ipureintro; omega
          isplitr; · iexact Hsv
          ileft; ipureintro; omega
      · ihave %hle := monoNatLbOwn_valid γf 1 f (uint.nat ms.Index') $$ Hfa Hlbf
        have hle := hle.2
        ileft; ipureintro; omega
  ispecialize Hrow2 $$ Hfa
  iexists i, A, m, c
  isplitl [Hrow2]
  · iunfold imageOk
    isplitr
    · iunfold bkImg
      isplitr; · iexact Hlb
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hmv
      isplitr; · iexact Hrk
      isplitr; · iexact Hconf
      iexact Hrow
    isplitr; · ipureintro; exact hidx
    iexact Hrow2
  iframe Hauth
  iexists pf
  iframe Hpa
  ipureintro; exact hpf.1


include package_sem in
/-- **`imageOk_of_certs`** (§4.3's statement, at today's names): the WAL's certificates from the synced bound `n`
(`walHistCertsK` at the hook `srvSnapSd γd γf`, the WAL client's), a crash prefix `Hs.take j` at or above `n` reading
as `σ`, and the data side's payload at the crash's data `D` give the image relation. -/
theorem imageOk_of_certs (k : SrvKN GF) (dd : GoString) (cl : Cluster) (sl : Option GName) (Hs : WalHist)
    (n j : Nat) (σ : StorContents) (D : backend.Data) (hnj : n ≤ j) (hj : j ≤ Hs.length)
    (hrd : walRead (Hs.take j) = some σ) (hrf : walReadFacts σ) :
    ⊢ walHistCertsK cl sl k.νk.sd Hs n -∗ srvKB k D D -∗
      ∃ (i : w64) (A : List EntryModel) (m : Membership) (c : Nat),
        imageOk k dd σ i A D m c ∗ monoNatAuthOwn k.γm 1 c ∗
        (∃ pf : Nat, monoNatAuthOwn k.γpf 1 pf ∗ ⌜pf ≤ uint.nat i⌝) := by
  iintro #Hc HKB
  ihave ⟨-, #Hsd⟩ := walHistCertsK_snapCert cl sl k.νk.sd Hs n j σ hnj hj hrd $$ Hc
  iapply (imageOk_of_snapDur k dd σ D hrf) $$ Hsd HKB

end image

end Robust
end EtcdGrove
end Perennial
