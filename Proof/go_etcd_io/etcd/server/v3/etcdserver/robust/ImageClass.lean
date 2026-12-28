/- Lean-first (no Rocq counterpart).

**The restart image for every deployment class** (issue #92, M6a; `notes/etcd-robust-plan.md` §4 M6: "widen
`imageOk`/`srvModeOk`: compaction progress, auth buckets, lease bucket"). What a backend recovered at a restart holds,
stated once for a deployment with auth on or off, leases of any mode and the compactor on or off: the restart image
of today (`srvDiskImageAt`'s backend clause, the scaffold's `bkImg`) with its auth buckets **a function of the
committed prefix** (`kvAuth γk L`) in place of the start's state `srvAuthSt0`.

The other two classes need no new text in the image (read on `lean` `7d248a11dd`):
- **compaction progress**: mvcc's `mvccImage D (kvModel γk A) (crevOf γk A) u` is at the committed prefix's compaction
  revision, an unfinished compaction recorded iff `u` (with the finished/scheduled meta keys, `mvcc.api.imageOk`);
- **leases**: `imageRestAt`'s `bkRestAtNAL (kvLeases γk L) …` is the records of the prefix's live leases, at TTLs at
  least the requested ones, in every lease mode.

So the general image `imageRestAtG` differs from `imageRestAt` in the auth conjunct only, and is the snapshot image's
`imageRestAtOn` at one log (`imageRestAtOn_iff_G`). At the auth setting `false` the two restart images agree
(`imageRestAt_iff_G`, `imageRestAt_of_G_off`: the KV invariant keeps no admin entry, `kvAuth_st0_of_lb`).

**The graceful stop reaches it at any auth setting** (`stop_imageAtG`): `stop_imageAt` without its premise
`γr.kv.au = false`, which it used only to turn the applied auth state into `srvAuthSt0`. The stop itself is proved
at any auth setting (2026-12-24), but hands back an image at auth off only (`srvStopImage`; at any retention since M6b-1,
2026-12-10; until then retention 0);
widening it further is M6b and later (#92 7554054006).

Nothing here is reached by a `Link`/`Results`; no `sorry`, no axiom.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts]

/-- **The restart image's server parts, for every deployment class** (pure): the stored consistent index `i`, some
stored term, the rest buckets but the auth ones the committed log `L`'s leased image (`bkRestAtNAL`, as
`imageRestAt`), and **the auth buckets at the auth state of `L`** (`kvAuth γk L`; `imageRestAt` has the start's
`srvAuthSt0`, true only while no admin entry is committed). -/
def imageRestAtG (γk : KVNames) (bootLog : List EntryM) (i : w64) (L : List EntryModel) (D : backend.Data) : Prop :=
  backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
    (∃ t : w64, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) ∧
    bkRestAtNAL γk.lt.mt (kvLeases γk L) γk.c0 bootLog L D ∧ authBucketsAt (kvAuth γk L) D

/-- **The two restart images agree where the auth state is the start's.** -/
theorem imageRestAt_iff_G {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (hst : kvAuth γk L = srvAuthSt0) :
    imageRestAt γk bootLog i L D ↔ imageRestAtG γk bootLog i L D := by
  unfold imageRestAt imageRestAtG
  rw [hst]

/-- **The snapshot image's server parts (`imageRestAtOn`) at one log are the general restart image.** -/
theorem imageRestAtOn_iff_G {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} : imageRestAtOn γk bootLog i L L D ↔ imageRestAtG γk bootLog i L D := Iff.rfl

/-- The general image's auth buckets. -/
theorem imageRestAtG_authAt {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAtG γk bootLog i L D) : authBucketsAt (kvAuth γk L) D :=
  h.2.2.2

/-- The general image's rest buckets but the auth ones (as `imageRestAt_rest`). -/
theorem imageRestAtG_rest {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAtG γk bootLog i L D) :
    ∃ f : w64 → w64, (leaseTTLsGeReq (kvLeases γk L) f ∧ leaseTTLsMt γk.lt.mt (kvLeases γk L) f) ∧
      ∀ n ∈ restBuckets, ¬ auth.authBkts n →
      D.lookup n = (apply.restLeasesWith f (kvLeases γk L).ids (restModel γk.c0 bootLog L)).bk.lookup n :=
  h.2.2.1

end defs

section offBridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **At the auth setting `false`, a general image of a committed log is today's restart image** (and back): the KV
invariant keeps no admin entry above `c0`, so the committed log's auth state is the start's (`kvAuth_st0_of_lb`). -/
theorem imageRestAt_of_G_off (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (bootLog : List EntryM)
    (i : w64) (D : backend.Data) (hau : γk.au = false) (hpre : γ.pre = []) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜imageRestAt γk bootLog i (γ.pre ++ A) D ↔ imageRestAtG γk bootLog i (γ.pre ++ A) D⌝ := by
  iintro #Hinv #Hr #HA
  imod kvAuth_st0_of_lb γ γk A hau $$ Hinv Hr HA with %hst
  imodintro
  ipureintro
  rw [hpre, List.nil_append]
  exact imageRestAt_iff_G hst

end offBridge

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The image clause of the stopped backend's data, at any auth setting** (`stop_imageAt` without its premise
`γr.kv.au = false`): the window's image `mergedImgM` of `D` at the applied index `ai` of the applied log `A`, with the
auth buckets at the applied auth state `sa` (the auth row's lent part), is the general restart image's backend clause:
the server's parts `imageRestAtG` (the auth buckets at `kvAuth γr.kv A`, which `sa` is), the state reachable and
short, and mvcc's image of the KV model's history at its compaction revision. -/
theorem stop_imageAtG (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames) (ai : w64)
    (A : List EntryModel) (x : apply.ApplyKV) (sa : auth.AuthState) (D : backend.Data)
    (hM : E.authMode = .on γa) :
    mergedImgM E.authMode E.lg γr ai A x.log x.crev D ∗ ⌜authBucketsAt sa D⌝ ∗
      isServerM s γ ci TM E ρ γr ∗ kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ⊢
      |={⊤}=> kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗
        ⌜imageRestAtG γr.kv γr.raft.raft.boot ai (γr.raft.pre ++ A) D ∧
          imageStOk (kvModel γr.kv A) (crevOf γr.kv A)⌝ ∗
        (∃ u : Bool, mvcc.api.mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u) ∗
        □ (⌜ai = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl ai (metaTermOf D)) := by
  iintro ⟨#Hmi, %hab, #Hsrv, Hka⟩
  iunfold mergedImgM at Hmi
  icases Hmi with ⟨%hobs, ⟨%u, #Him⟩, #Hrow⟩
  obtain ⟨hci, hterm, hrest, hre⟩ := hobs
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave %Hrw := srvKVInvsM_rows true s E γr $$ Hki
  ihave #Hinvs := srvKVInvsM_true s E γr $$ Hki
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  ihave %hraft := srvRaftLogInv_fresh γr.raft $$ HrI
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hal, %Hch'⟩
  iunfold kvAppliedLOn at Hal
  icases Hal with ⟨#HA, Hhi, Hc, %Hl⟩
  imod kv_log_plainOn γr.raft γr.kv A $$ HkI HrI HA with %Hpl
  have hlm : γr.kv.lm = E.lm := (Hrw rfl).1
  imodintro
  isplitl [Hhi Hc]
  · iunfold kvAppliedOn
    isplitl [Hhi Hc]
    · iunfold kvAppliedLOn
      iframe HA Hhi Hc
      ipureintro; exact Hl
    ipureintro; exact Hch'
  have hxl : x.log = kvModel γr.kv A := by show x.log = (kvFold γr.kv A).2.1; rw [← Hl]
  have hsa : sa = kvAuth γr.kv A := by show sa = (kvFold γr.kv A).1; rw [← Hl]
  have hpre : γr.raft.pre = [] := by rw [hraft]
  rw [hM] at hrest
  have hT : (if E.lg then appliedTableM γr A else []) =
      kvLeases γr.kv (γr.raft.pre ++ A) := by
    cases hlg : E.lg
    · have hl0 : γr.kv.lm = .none := hlm.trans (apply.AEnv.lm_of_lg_false hlg)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpre, List.nil_append, kvLeasesOn_none _ A (hl0 ▸ Hpl)]
    · simp only [↓reduceIte, appliedTableM_true]
  rw [hT] at hrest
  obtain ⟨f, hf, hb⟩ := hrest
  isplitr
  · ipureintro
    refine ⟨⟨hci, hterm, ⟨f, ?_, fun n hn hna => ?_⟩, ?_⟩, ?_⟩
    · simpa [hpre] using hf
    · have h := hb n hn (by
        by_cases hc : membership.clusterBkts n
        · exact Or.inl hc
        · exact Or.inr ⟨hc, hna⟩)
      simpa [hpre] using h
    · rw [hpre, List.nil_append, ← hsa]; exact hab
    · rw [← hxl, ← Hch'.2]; exact hre.1
  isplitr
  · iexists u
    rw [← hxl, ← Hch'.2]
    iexact Him
  iexact Hrow

/-- **`stop_imageAt` from the general lemma**: at the auth setting `false` the general image is today's
(`imageRestAt_of_G_off`), so `stop_imageAtG` gives `stop_imageAt`'s conclusion. (A check that `stop_imageAtG` is
`stop_imageAt` widened, not a different statement.) -/
theorem stop_imageAt_of_G (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames) (ai : w64)
    (A : List EntryModel) (x : apply.ApplyKV) (sa : auth.AuthState) (D : backend.Data)
    (hM : E.authMode = .on γa) (hau : γr.kv.au = false) :
    mergedImgM E.authMode E.lg γr ai A x.log x.crev D ∗ ⌜authBucketsAt sa D⌝ ∗
      isServerM s γ ci TM E ρ γr ∗ kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ⊢
      |={⊤}=> kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗
        ⌜imageRestAt γr.kv γr.raft.raft.boot ai (γr.raft.pre ++ A) D ∧
          imageStOk (kvModel γr.kv A) (crevOf γr.kv A)⌝ ∗
        (∃ u : Bool, mvcc.api.mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u) ∗
        □ (⌜ai = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl ai (metaTermOf D)) := by
  iintro ⟨#Hmi, %hab, #Hsrv, Hka⟩
  ihave #Hsrv' := Hsrv
  iunfold isServerM at Hsrv'
  icases Hsrv' with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave #Hinvs := srvKVInvsM_true s E γr $$ Hki
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  ihave %hraft := srvRaftLogInv_fresh γr.raft $$ HrI
  have hpre : γr.raft.pre = [] := by rw [hraft]
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hal, %Hch'⟩
  iunfold kvAppliedLOn at Hal
  icases Hal with ⟨#HA, Hhi, Hc, %Hl⟩
  imod imageRestAt_of_G_off γr.raft γr.kv A γr.raft.raft.boot ai D hau hpre $$ HkI HrI HA with %hiff
  imod stop_imageAtG s γ ci TM E ρ γr γa ai A x sa D hM $$ [Hmi Hsrv Hhi Hc] with ⟨Hka, %hG, Hu, Hrow⟩
  · iframe Hmi Hsrv
    isplitr; · ipureintro; exact hab
    iunfold kvAppliedOn
    isplitl [Hhi Hc]
    · iunfold kvAppliedLOn
      iframe HA Hhi Hc
      ipureintro; exact Hl
    ipureintro; exact Hch'
  imodintro
  iframe Hka Hu Hrow
  ipureintro
  exact ⟨hiff.2 hG.1, hG.2⟩

end stop

end EtcdGrove
end Perennial
