/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt's WAL helper; branch `robust-m4-bt-wal2/2026-12-09`, not for landing).** The restart
store's instance of CORE's generic WAL lens (`bootRestartG.lens`, `BootRestartG.lean`): `Wt := walRWQ γw γk γhw`,
`RowsT := walClosedRows a`, `RowsP := True`, `Sl :=` the store with the area's invariants `walAreaInv a`, phases `o0 = o` (undropped) and `o1 = o.drop`, the
member and cluster ids the pinned `o.ic`.

- `walClosed_newestPair`: the files' newest valid snapshot pair, at cut `0`, is `σ`'s base (`hnp`; the pure core of
  `wal.ValidSnapshotEntries.specFilesR_of_spec`).
- `walRestartPostH`: what the handle step leaves of the store for the caller (`PostH`): the handle chosen, the store at
  `walRep h`, the caller's half at the dropped abstract state, the reopened WAL's history `walHistH`.
- `bootRestartG.lens_storeR`: the lens, from `walStoreR_lentQ` (S0 reshape R3), `walClosedRows_at`, `walClosedRows_unlF`,
  `walClosedRows_drop` and `walStoreR_openStep`, at `PostW := bootWalPostG … (walRestartPostH …)`.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartProbes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The files' newest valid snapshot pair is `σ`'s base** (`bootRestartG.lens`'s `hnp`), at cut `0`. -/
theorem walClosed_newestPair {id cid : w64} {σ : StorContents} {Hs : WalHist} {d : WalDur}
    (h : walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) :
    some (basePair σ) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) := by
  obtain ⟨hfc, hcut, -⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfc
  cases hsn : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
  | none =>
    exfalso
    rw [walNewestPair_none, hcut] at hsn
    simp [walValidSnaps] at hsn
  | some s =>
    have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsn.symm⟩ hcut
    unfold basePair; rw [hb]

/-- (4(b) A3, run 12) **Go's `inLog` over the WAL's lent entries is `inLog` over the read** (`catchUpKit`'s
`catchUpInLog so ents` with the snapshot at the read's base pair and the entries contiguous above it, the read's
entries their unwrapped form): what case (A)'s `Qsv` records and `hA` compares. -/
theorem catchUpInLog_σ {σ : StorContents} {so : Option SnapC} {ents : List EntryM} {ci ciTerm : w64}
    (hp : snapPairOf (so.map SnapC.model) = basePair σ) (he : ents.map walEntUnwrap = σ.ents)
    (hidx : ∀ (k : Nat) (e : EntryM), ents[k]? = some e →
      uint.nat e.Index' = uint.nat (snapPairOf (so.map SnapC.model)).1 + k + 1)
    (h : catchUpInLog so ents ci ciTerm) : catchUpInLogσ σ (uint.nat ci) ciTerm := by
  obtain ⟨e, hl, h1, h2, h3⟩ := h
  rw [hp] at h1 h3 hidx
  have hb : uint.nat (basePair σ).1 = σ.b := rfl
  rw [hb] at h1 h3 hidx
  have hne : ents ≠ [] := by intro hn; rw [hn] at hl; simp at hl
  have hlen : 0 < ents.length := List.length_pos_iff.mpr hne
  have hlast : ents[ents.length - 1]? = some e := by
    rw [List.getLast?_eq_getElem?] at hl; exact hl
  have hei := hidx _ _ hlast
  have hσl : σ.ents.length = ents.length := by rw [← he, List.length_map]
  refine ⟨h1, ?_, ?_⟩
  · unfold StorContents.last; rw [hσl]; omega
  · rw [← he, List.getElem?_map, Option.map_map]
    rw [← h3]
    congr 1
    funext x
    exact walEntUnwrap_term x

end pure

section lens
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- (#92 (C) route (ii), bootfix r4) **The pure facts `walHistH` gives of its history** (`walHistH_facts`' at
`sized = true`): what `catchUpStore_hA` reads of the history past case (A)'s record. -/
def walHistFacts (h : WalH GF) (Hs : WalHist) : Prop :=
  ∃ d : WalDur, d.metadata = h.md ∧ d.sized = true ∧ (true = true → walEntsSized d.H) ∧
    walSrvHist d.H = Hs ∧ d.cut = 0 ∧ d.pur = 0

/-- (#92 (C) route (ii), bootfix r5) **Which of catch-up's records is being written** (`bootstrap.go:792`, :801, :804
at fork `ffcd2bf6`), over the restart's opened history `walRestartHist Ho` (the first open's, with the read `σ`): case
(A)'s `Save(st, nil)` on it (`inLog`), case (B)'s `SaveSnapshot` on it, or case (B)'s `Save(st, nil)` after that
snapshot record (`¬ inLog`). What the history holder needs to extend its tie (`bootFixOf_catchupA/B`). -/
def catchUpRecCase (Ho : WalHist) (σ : StorContents) (i t rt : w64) (cs : ConfStateM) (al : Bool) (Hc : WalHist)
    (op : WalOp) : Prop :=
  (Hc = walRestartHist Ho ∧ op = WalOpG.save (catchUpHS σ.hs i t rt) [] ∧ catchUpInLogσ σ (uint.nat i) t) ∨
  (Hc = walRestartHist Ho ∧ op = WalOpG.snap (catchUpMeta cs i t) al ∧ ¬ catchUpInLogσ σ (uint.nat i) t) ∨
  (Hc = walRestartHist Ho ++ [WalOpG.snap (catchUpMeta cs i t) al] ∧ op = WalOpG.save (catchUpHS σ.hs i t rt) [] ∧
    ¬ catchUpInLogσ σ (uint.nat i) t)

/-- (#92 (C) route (ii)) The WAL `h`'s records synced up to `m` (at the handle's own share). -/
abbrev walHSyncedLb (h : WalH GF) (m : Nat) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m

/-- (#92 (C) route (ii), bootfix r4; ledger "#92 (C) brSlotAcc") **Who holds the restart's WAL history between the first
open and the caller** (the store instance's view of it, abstract: the dist level instantiates it with the run's keep
slot `brSlotAcc` and the crash-stable history invariant `brHInv`). Code holds `Qa h Hs` (the history `Hs` of the open
WAL `h`, held elsewhere); `Pc` before the first open, `Pshut Hs` in case (B)'s Close-to-reopen window. The laws, each
at the mask `⊤` (the slot's namespace `Ns` opened in between where noted):
* (open) the first open's shot: the slot's quarter `walHdlQ γhw`; back the shot, the keep, the history read as `Ho`,
  synced to its end, its crash facts, to `Qa`;
* (settle) the second one-shot at the same handle (cases (A) and not-ahead);
* (rec) one of catch-up's records (`catchUpHook`'s shape, `Go`: bootstrap.go:792, :801, :804 at fork `ffcd2bf6`) as an
  update over the history, committing at `Qa` past the record with the history's facts (no `notCrashed`: inside the
  WAL op's atomic update);
* (peek) the identity update (case (B)'s `Close`, :813);
* (take) the history out, synced to its end, at case (B)'s reopen (before its files are lent), to `Pshut`;
* (reopen) case (B)'s reopen shot (:815): the slot's quarter `walHdlQ γhw2` and the closed handle's keep; back the
  reopened history to `Qa`. -/
def walHistLaws (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) : IProp GF :=
  iprop(
    -- (open)
    (□ (Pc -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={⊤, ⊤ \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw ∗
        ∀ (h : WalH GF) (Hs0 : WalHist), ⌜h.toWalA = a ∧ walRead Hs0 = walRead Ho ∧ walOkFrom Hs0.length Hs0⌝ -∗
          walHdlS γhw h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ walHSyncedLb h Hs0.length ={⊤ \ ↑Ns, ⊤}=∗
          Qa h Hs0)) ∗
    -- (settle)
    (□ ∀ (h : WalH GF) (Hc : WalHist), ⌜h.toWalA = a⌝ -∗ Qa h Hc -∗ walHdlS γhw h -∗ walHdlP γhw2 -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={⊤, ⊤ \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlP γhw2 ∗ walHdlQ γhw2 ∗
        (walHdlS γhw2 h ={⊤ \ ↑Ns, ⊤}=∗ Qa h Hc)) ∗
    -- (rec)
    (□ ∀ (h : WalH GF) (Hc : WalHist) (op : WalOp) (σ0 : StorContents) (rt : w64) (cs : ConfStateM) (al : Bool)
        (R : IProp GF),
      ⌜σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧ catchUpRecCase Ho σ i t rt cs al Hc op ∧
        walRead (Hc ++ [op]) = some σ0⌝ -∗
      □ srvRtCert cl i rt -∗ Qa h Hc -∗ R -∗
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }> @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [op]) true,
          COMM (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [op])⌝ ∗ Qa h (H ++ [op]) ∗ R)) Hs }>) ∗
    -- (peek)
    (□ ∀ (h : WalH GF) (Hc : WalHist) (R : IProp GF), Qa h Hc -∗ R -∗
      AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
        <{ walHistH h Hs s, COMM (fun H => iprop(⌜H = Hc⌝ ∗ Qa h H ∗ R)) Hs }>) ∗
    -- (take)
    (□ ∀ (h : WalH GF) (Hc : WalHist), ⌜h.toWalA = a⌝ -∗ Qa h Hc -∗ walHdlS γhw h -∗ walHdlP γhw2 -∗
      walHSyncedLb h Hc.length -∗ £ 1 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlP γhw2 ∗ walHistH h Hc true ∗ Pshut Hc) ∗
    -- (reopen)
    (□ ∀ Hs : WalHist, Pshut Hs -∗ £ 1 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      |={⊤, ⊤ \ ↑Ns}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw2 ∗
        (∃ h0 : WalH GF, ⌜h0.toWalA = a⌝ ∗ walHdlS γhw h0 ∗ srvWalKeep h0) ∗
        ∀ (h : WalH GF) (Hs0 : WalHist),
          ⌜h.toWalA = a ∧ walRead Hs0 = walRead Hs ∧ walOkFrom Hs0.length Hs0 ∧ ¬ catchUpInLogσ σ (uint.nat i) t ∧
            walRead Hs0 ≠ some σ⌝ -∗
          walHdlS γhw2 h -∗ srvWalKeep h -∗ walHistH h Hs0 true -∗ walHSyncedLb h Hs0.length ={⊤ \ ↑Ns, ⊤}=∗
          Qa h Hs0))

instance walHistLaws_persistent (Ns : Namespace) (a : WalA GF) (γhw γhw2 : GName) (Ho : WalHist) (cl : Cluster)
    (σ : StorContents) (i t : w64) (D : backend.Data) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) :
    Persistent (walHistLaws (GF := GF) Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa) := by
  unfold walHistLaws; infer_instance

/-- **What the handle step leaves of the restart's store for the caller** (`bootWalPostG`'s `PostH`): the handle `h`
chosen (`walHdlS`) at the pinned incarnation and metadata, the store at `walRep h`, the caller's half at the dropped
abstract state, the reopened WAL's history (walarm step 2: the caller hands it to raft), and the run's `srvWalKeep h`
(P-C3: the area's crash token, handed over from the closed rows, with the area's invariants). -/
def walRestartPostH (X : WalAbs → IProp GF) (γw γhw : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (h : WalH GF) : IProp GF :=
  iprop(walHdlS γhw h ∗ ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗
    walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h)

/-- (4(b), H1) **What the first open leaves of the restart's store for the caller** (`bootWalPostG`'s `PostH`, before
catch-up): `walRestartPostH` with the store still at `walRepR`'s view (the current handle may still move, at catch-up's
reopen) and code's half of the second one-shot `γhw2`. `walStoreR_settle` turns it, with the slot's quarter of `γhw2`,
into `walRestartPostH2` at `h` when catch-up does not reopen. -/
def walRestartPostR (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh) (md : WalMeta) (h : WalH GF) : IProp GF :=
  iprop(walHdlS γhw h ∗ ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic) ∗
    Qa h (walRestartHist o.Hs) ∗ walHSyncedLb h (walRestartHist o.Hs).length)

/-- (4(b), H1, coordinator-E #84 7595595651) **`walRestartPostH` at the current handle**: after catch-up's reopen
(case (B)) the handle is the second one-shot's; otherwise the first's, with the second unshot (code's half and the
slot's quarter, which the post returns), or shot at the same handle (`walStoreR_settle`). `walRestartPostH` is its
instance with `γhw2` unshot (`walRestartPostH_2`). -/
def walRestartPostH2 (X : WalAbs → IProp GF) (γw γhw γhw2 : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta)
    (h : WalH GF) : IProp GF :=
  iprop(((walHdlS γhw h ∗ walHdlP γhw2 ∗ walHdlQ γhw2) ∨ (∃ h0 : WalH GF, walHdlS γhw h0 ∗ walHdlS γhw2 h)) ∗
    ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w)

theorem walRestartPostH_2 (X : WalAbs → IProp GF) (γw γhw γhw2 : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta)
    (h : WalH GF) :
    walRestartPostH X γw γhw tok o md h ∗ walHdlP γhw2 ∗ walHdlQ γhw2 ⊢ walRestartPostH2 X γw γhw γhw2 tok o md h := by
  unfold walRestartPostH walRestartPostH2
  iintro ⟨⟨#HS, %hp, Hst, Hg, -, -⟩, Hp2, Hq2⟩
  iframe Hst Hg
  isplitl [Hp2 Hq2]
  · ileft; iframe HS Hp2 Hq2
  ipureintro; exact hp

/-- (4(b) steps 5-6, A3, ledger 2026-12-10 "4(b) run 6") **What catch-up's case (A) leaves of the first open's
result** (`Save(st, nil)` on the open handle, no reopen): `walRestartPostR` with code's history at `Hh` (the caught-up
history) in place of `walRestartHist o.Hs`; the store, its abstract state and the pins untouched (the open arm stays
lent at the first open's synced mark, stale-tolerant). `walRestartPostR` is its instance at `walRestartHist o.Hs`
(`walRestartPostR_RA`). -/
def walRestartPostRA (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh) (Hh : WalHist) (md : WalMeta) (h : WalH GF) : IProp GF :=
  iprop(walHdlS γhw h ∗ ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic) ∗
    Qa h Hh ∗ walHSyncedLb h Hh.length)

theorem walRestartPostR_RA (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh) (md : WalMeta) (h : WalH GF) :
    walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md h ⊣⊢
      walRestartPostRA a X γw γk γhw γhw2 γnm γds tok Qa o (walRestartHist o.Hs) md h := by
  unfold walRestartPostR walRestartPostRA; exact .rfl

/-- (4(b) steps 5-6, A3; #92 (C) route (ii)) **Case (A)'s result settled** (and the not-ahead one): the second one-shot
shot at the same handle, with the slot's quarter (`walHistLaws`' (settle), the slot's namespace `Ns` open around the
store's), the post at any phase `o'` with the store's abstract state, the incarnation and ids of `o` and the caught-up
history `Hh` as its restart history; code's view of the history and its synced mark given back. -/
theorem walRestartPostRA_settle (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (Ns : Namespace) (Ho : WalHist) (cl : Cluster)
    (σ : StorContents) (i t : w64) (D : backend.Data) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (o o' : WalRPh) (Hh : WalHist) (md : WalMeta)
    (h : WalH GF) (ha : h.toWalA = a)
    (ho' : o'.drop.w = o.drop.w ∧ o'.iw = o.iw ∧ o'.ic = o.ic ∧ walRestartHist o'.Hs = Hh)
    (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ walRestartPostRA a X γw γk γhw γhw2 γnm γds tok Qa o Hh md h ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRestartPostH2 X γw γhw γhw2 tok o' md h ∗
        Qa h Hh ∗ walHSyncedLb h Hh.length := by
  obtain ⟨hw, hi, hic, hH⟩ := ho'
  unfold walRestartPostRA
  iintro ⟨#HL, ⟨#HS, %hp, Hst, Hg, Hp2, -, HQ, #Hsy⟩, Hnc⟩
  iunfold walHistLaws at HL
  icases HL with ⟨-, #Hset, -⟩
  imod Hset $$ %h %Hh %ha HQ HS Hp2 Hnc with ⟨Hnc, Hp2, Hq2, Hk⟩
  imod walStoreR_settle a X γw γk γhw γhw2 γnm γds tok h ha (⊤ \ ↑Ns) hNs $$ [Hst HS Hp2 Hq2 Hnc]
    with ⟨Hnc, #HS2, Hst⟩
  · iframe Hst HS Hp2 Hq2 Hnc
  imod Hk $$ HS2 with HQ
  imodintro
  iframe Hnc HQ Hsy
  unfold walRestartPostH2
  rw [hw]
  iframe Hst Hg
  isplitr
  · iright; iexists h; iframe HS HS2
  ipureintro; rw [hi, hic]; exact hp

/-- (4(b), coordinator-E #84 7594968835 Q4, 7595595651 N2) **The caller's per-record update during catch-up** (the 4(a)
per-record pattern lifted): for each of catch-up's records `op` appended to the history `H` (its snapshot record at the
backend's `(i, t)` and members' conf state, or its hard state `catchUpHS σ.hs i t rt`), the caller's state `Qa` moves
from `H` to `H ++ [op]`, inside the record's atomic update (mask: the WAL's updates' less the store's invariant), with a
later credit (the slot is an invariant whose write takes one, N2) and the raft term's certificate (`rt` nonzero,
`□ srvRtCert cl i rt`: what both cases of catch-up's view `rkBootView` give, R6-2 #84 7599775724). Go: the records are `SaveSnapshot`
(bootstrap.go:801, which syncs on its own, wal.go:1586-1588) and `Save(st, nil)` (:792, :804). Graceful and not-ahead
callers take `Qa := fun _ => True`. -/
def catchUpHook (cl : Cluster) (σ : StorContents) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF) :
    IProp GF :=
  iprop(□ ∀ (H : WalHist) (op : WalOp) (σ0 : StorContents) (rt : w64) (cs : ConfStateM) (al : Bool),
    ⌜σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧
      (op = WalOpG.snap (catchUpMeta cs i t) al ∨ op = WalOpG.save (catchUpHS σ.hs i t rt) []) ∧
      walRead (H ++ [op]) = some σ0⌝ -∗
    □ srvRtCert cl i rt -∗ £ 1 -∗ Qa H ={WalFs.walAuMask \ ↑walStoreN}=∗ Qa (H ++ [op]))

instance catchUpHook_persistent (cl : Cluster) (σ : StorContents) (i t : w64) (D : backend.Data)
    (Qa : WalHist → IProp GF) : Persistent (catchUpHook cl σ i t D Qa) := by
  unfold catchUpHook; infer_instance

/-- The trivial hook (`Qa := fun _ => True`): graceful and not-ahead callers. -/
theorem catchUpHook_true (cl : Cluster) (σ : StorContents) (i t : w64) (D : backend.Data) :
    ⊢ catchUpHook (GF := GF) cl σ i t D (fun _ => iprop(True)) := by
  unfold catchUpHook
  iintro !> %_ %_ %_ %_ %_ %_ %_ _ _ _
  imodintro; itrivial

/-- (4(b) steps 5-6, A3, run 7) **An update of the history from code's own `walHistH`** (no invariant: the caller holds
the history): committing at the history held, with a private resource `P` the commit consumes, `Q` at that history.
What catch-up's per-record updates (`catchUpKit`'s AUs, through `walHistH_saveAU`/`walHistH_saveSnapAU`) are built from;
the commit is where the caller's hook fires. -/
theorem walHistH_ownAU (h : WalH GF) (Hc : WalHist) (sized : Bool) (op : WalOp) (P : IProp GF)
    (Q : WalHist → IProp GF) :
    walHistH h Hc sized ∗ P ∗ (P -∗ walHistH h (Hc ++ [op]) sized ={WalFs.walAuMask}=∗ Q Hc) ⊢
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }> @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [op]) sized, COMM Q Hs }> := by
  refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
  iintro ⟨-, Hall⟩
  unfold atomic_acc
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose
  icases Hall with ⟨Hh, HP, Hw⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists Hc
  iframe Hh
  isplit
  · iintro Hh
    imod Hclose
    imodintro
    iframe Hh HP Hw
  · iintro Hh
    imod Hclose
    iapply Hw $$ HP Hh

/-- (4(b) steps 5-6, A3, run 7; #92 (C) route (ii)) **Catch-up's `Save(st, nil)` update, in `catchUpKit`'s form**
(case (A)'s, and case (B)'s second record): `walHistLaws`' (rec) at the hard-state record, through `walHistH_saveAU`
(no entries), over the area `a` of the handle `h`. Its commit names the history the record was appended to. -/
theorem catchUp_saveKitAU (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (σ0 : StorContents) (rt : w64)
    (cs : ConfStateM) (al : Bool) (R : IProp GF)
    (hpre : σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧
      catchUpRecCase Ho σ i t rt cs al Hc (WalOpG.save (catchUpHS σ.hs i t rt) []) ∧
      walRead (Hc ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) = some σ0) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ □ srvRtCert cl i rt ∗ R ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc
            { d with H := d.H ++ [(WalOpG.save (catchUpHS σ.hs i t rt) ([] : List EntryM)).toRaw] },
          COMM (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []])⌝ ∗
            Qa h (H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) ∗ R)) (walSrvHist d.H) }>)) := by
  subst ha
  iintro ⟨#HL, HQ, #Hrc, HR⟩
  iunfold walHistLaws at HL
  icases HL with ⟨-, -, #Hrec, -⟩
  ihave HAU := Hrec $$ %h %Hc %(WalOpG.save (catchUpHS σ.hs i t rt) []) %σ0 %rt %cs %al %R %hpre Hrc HQ HR
  have e := walHistH_saveAU h true (catchUpHS σ.hs i t rt) ([] : List EntryC)
    (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []])⌝ ∗
      Qa h (H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) ∗ R)) (fun _ hc => absurd hc List.not_mem_nil)
  simp only [List.map_nil] at e
  iapply e
  iexact HAU

/-- (4(b) steps 5-6, A3, run 7; #92 (C) route (ii)) **Catch-up's `SaveSnapshot` update, in `catchUpKit`'s form**
(case (B)'s first record): `walHistLaws`' (rec) at the snapshot record, through `walHistH_saveSnapAU`. -/
theorem catchUp_snapKitAU (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (σ0 : StorContents) (rt : w64)
    (cs : ConfStateM) (al : Bool) (R : IProp GF)
    (hpre : σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧
      catchUpRecCase Ho σ i t rt cs al Hc (WalOpG.snap (catchUpMeta cs i t) al) ∧
      walRead (Hc ++ [WalOpG.snap (catchUpMeta cs i t) al]) = some σ0) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ □ srvRtCert cl i rt ∗ R ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc { d with H := d.H ++ [WalOpG.snap (catchUpMeta cs i t) al] },
          COMM (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [WalOpG.snap (catchUpMeta cs i t) al])⌝ ∗
            Qa h (H ++ [WalOpG.snap (catchUpMeta cs i t) al]) ∗ R)) (walSrvHist d.H) ∗
            monoListLbOwn h.γh (d.H ++ [WalOpG.snap (catchUpMeta cs i t) al]) }>)) := by
  subst ha
  iintro ⟨#HL, HQ, #Hrc, HR⟩
  iunfold walHistLaws at HL
  icases HL with ⟨-, -, #Hrec, -⟩
  ihave HAU := Hrec $$ %h %Hc %(WalOpG.snap (catchUpMeta cs i t) al) %σ0 %rt %cs %al %R %hpre Hrc HQ HR
  iapply (walHistH_saveSnapAU h true (catchUpMeta cs i t) al
    (fun H => iprop(⌜H = Hc ∧ walHistFacts h (H ++ [WalOpG.snap (catchUpMeta cs i t) al])⌝ ∗
      Qa h (H ++ [WalOpG.snap (catchUpMeta cs i t) al]) ∗ R)))
  iexact HAU

/-- (4(b) A3, run 12) **The identity update of code's own history** (`walHistH_ownAU` appending no record): what
`walHistH_closeAUK` takes, for `Close(.shared)` on catch-up's error (`lensA.hclose`) and in case (B). -/
theorem walHistH_ownAU0 (h : WalH GF) (Hc : WalHist) (sized : Bool) (P Q : IProp GF) :
    walHistH h Hc sized ∗ P ∗ (P -∗ walHistH h Hc sized ={WalFs.walAuMask}=∗ Q) ⊢
      AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
        <{ walHistH h Hs s, COMM Q }> := by
  refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
  iintro ⟨-, Hall⟩
  unfold atomic_acc
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose
  icases Hall with ⟨Hh, HP, Hw⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists Hc, sized
  iframe Hh
  isplit
  · iintro Hh
    imod Hclose
    imodintro
    iframe Hh HP Hw
  · iintro Hh
    imod Hclose
    iapply Hw $$ HP Hh

/-- (4(b) A3, run 14) **An update's commit weakened** (single binder `d`, no `∀` binder: `catchUpKit`'s updates'
shape): the store's kit posts (`Qsv`, `Qsn`, `Qcl`) package what the record updates commit with. -/
theorem aupdD_comm_wand (E : CoPset) (α β : WalDur → IProp GF) (Q Q' : WalDur → IProp GF) :
    (AU <{ ∃∃ d : WalDur, α d }> @ E, ∅ <{ β d, COMM Q d }>) ∗ (∀ d, Q d -∗ Q' d) ⊢
      AU <{ ∃∃ d : WalDur, α d }> @ E, ∅ <{ β d, COMM Q' d }> := by
  iintro ⟨Hau, Hw⟩
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%d, Hr, Hcl⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hr
  isplit
  · iintro Hr
    icases Hcl with ⟨Habort, -⟩
    imod Habort $$ Hr with Hau
    imodintro
    iframe Hau Hw
  · iintro Hr
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    imod Hcommit $$ Hr with HQ
    imodintro
    iapply Hw $$ HQ

/-- (4(b) A3, run 14; #92 (C) route (ii)) **Catch-up's case (B) `Close`, in `catchUpKit`'s form**: from code's view
`Qa h Hc` and a frame `R`, `Close`'s update over the WAL's durable state (`walHistH_closeAUKH` over `walHistLaws`'
(peek)), whose commit names the durable records' history (`= Hc`) and gives the view back with the frame. -/
theorem catchUp_closeKitAU (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (R : IProp GF) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ R ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc d,
          COMM (fun H => iprop(⌜H = Hc⌝ ∗ Qa h H ∗ R)) (walSrvHist d.H) }>)) := by
  subst ha
  iintro ⟨#HL, HQ, HR⟩
  iunfold walHistLaws at HL
  icases HL with ⟨-, -, -, #Hpk, -⟩
  iapply walHistH_closeAUKH h (fun H => iprop(⌜H = Hc⌝ ∗ Qa h H ∗ R))
  iapply Hpk $$ %h %Hc %R HQ HR

/-- (4(b) A3, run 12; `lensA.hclose`'s store instance, P10-1, coordinator-E #84 7601674536) **What `Close(.shared)`
takes on catch-up's error**, from the first open's result: `wal.restartOkL_share` gives the handle's whole share and
purge right, and code's history (`walRestartPostR`'s `walHistH`) the close update (`walHistH_closeAUK` over the
identity update). The rest is dropped: the restart fails. -/
theorem catchUpStore_close [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (Ns : Namespace) (cl : Cluster) (i t : w64) (D : backend.Data) (Pc : IProp GF)
    (Pshut : WalHist → IProp GF) (Qa : WalH GF → WalHist → IProp GF) (Kr : IProp GF) (w : Loc) (γs : WalFs.WalShN) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop((∃ h : WalH GF, ⌜h.toWalA = a ∧ h.γ = γs⌝ ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs ∗
        walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md h) ∗
      walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa ∗ Kr) ⊢
      |={⊤}=> WalFs.walOpenWS a.Sio walSrvP walSrvMr w a.dir γs 1 ∗ WalFs.walPurgeW w a.dir ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir γs.inc d }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI a.dir γs.inc d, COMM True }>) := by
  iintro ⟨⟨%h, %hh, Hok, HR⟩, #HL, -⟩
  obtain ⟨ha, hγ⟩ := hh
  subst ha hγ
  ihave Hs := (wal.restartOkL_share cfg o.ic.1 o.ic.2 w h σ o.Hs).1 $$ Hok
  icases Hs with ⟨Ho, Hp, %hw, -⟩
  subst hw
  iunfold walRestartPostR at HR
  icases HR with ⟨-, -, -, -, -, -, HQ, -⟩
  iunfold storage.walOpen at Ho
  icases Ho with ⟨Hws, #Hao, -⟩
  iunfold walPurgeRight at Hp
  imodintro
  iframe Hws Hp Hao
  iapply (aupdD_comm_wand WalFs.walAuMask _ _
    (fun d => iprop(⌜walSrvHist d.H = walRestartHist o.Hs⌝ ∗ Qa h (walSrvHist d.H) ∗ True)) (fun _ => iprop(True)))
  isplitl [HQ]
  · iapply (catchUp_closeKitAU h h.toWalA rfl cl σ i t D Ns γhw γhw2 o.Hs Pc Pshut Qa (walRestartHist o.Hs) iprop(True))
    iframe HL HQ
  · iintro %_ _; itrivial

/-- (4(b) A3, run 12; P8's store instance, coordinator-E #84 7600881143) **The backend's part of catch-up's kit**
(`lensA`'s `KrB be` in the store's instance): the backend `be` that `buildConfStateFromV3store` reads in case (B),
holding a member, its members bucket `D`'s, with the resources `catchUpKit`'s case (B) takes and its `reopenK` gives
back (`bkRPool`, `threadTok`, `rbOwnIn`; `isBackend` and `rbNoClaim` persistent). The backend's names `kb Wb Pk bk`
are parameters (run 17, P16-1, coordinator-E #84 7604489483), so that the caller gets back the backend it lent. -/
def catchUpBkAt (D : backend.Data) (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData)
    (be : GoInterface) : IProp GF :=
  iprop(⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #kb.be ∧
      membership.membersDecode bk ∧ (membership.membersOfBk bk).1 ≠ ∅ ∧ kb.P.has mvcc.membersBI ∧
      kb.P.has mvcc.membersRemovedBI ∧ (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅⌝ ∗
    backend.isBackend kb.γB kb.P Wb Pk kb.be ∗ backend.bkRPool kb.γB kb.P kb.be ∗ threadTok ∗
    backend.rbNoClaim kb.γB kb.P membership.memberBkts ∗ backend.rbOwnIn kb.γB membership.memberBkts bk)

/-- (4(b) A3, run 12; P8 R8-1) **The first open's result at the share's names `γs`** (`lensA.PostWg` in the store's
instance): `bootWalPostG`'s handle with its names. -/
def catchUpPostWg (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (w : Loc) (γs : WalFs.WalShN) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.toWalA = a ∧ h.γ = γs⌝ ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs ∗
    walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md h)

/-- (4(b), H1; #92 (C) route (ii)) **What catch-up's reopen leaves of the store** (`walOpenPost2H` with code's view
`Qa` of the reopened history, held by `walHistLaws`' (reopen), and its synced mark in place of the history and the
keep). -/
def walOpenPost2 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γhw γhw2 : GName) (tok : IProp GF) (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh) (md : WalMeta) (w : Loc) :
    IProp GF :=
  iprop(∃ (h : WalH GF) (σ : StorContents), (∃ h0 : WalH GF, walHdlS γhw h0 ∗ walHdlS γhw2 h) ∗
    ⌜h.toWalA = a ∧ h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧ walRead o.Hs = some σ⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.w ∗
    Qa h (walRestartHist o.Hs) ∗ walHSyncedLb h (walRestartHist o.Hs).length ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs)

/-- (4(b) A3, run 12) **The WAL's result at catch-up's continuation point** (`lensA.PostWA` in the store's instance):
not ahead or on the read's own path (`hsame`), the first open's result at `(σ, o.Hs)` with the caller's state and the
slot's quarter of `γhw2` back; ahead, `catchUpRes` at a nonzero raft term `rt` (certified, `□ srvRtCert cl i rt`) and a
conf state of `D`, the caller's state at the new history, and either case (A)'s handle (no reopen, `walRestartPostRA`
at the new history, the slot's quarter to settle it) or case (B)'s reopen (`walOpenPost2` at the closed phase of the
new history). What A4's `hPostWA` reads. -/
def catchUpPostWA (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents) (md : WalMeta)
    (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalH GF → WalHist → IProp GF) (w : Loc) (σ' : StorContents)
    (Hs' : WalHist) : IProp GF :=
  iprop((⌜σ' = σ ∧ Hs' = o.Hs⌝ ∗
      bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md) w) ∨
    (∃ (rt : w64) (cs : ConfStateM) (al : Bool),
      ⌜rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧ (σ', Hs') = catchUpRes σ o.Hs i t rt cs al⌝ ∗ □ srvRtCert cl i rt ∗
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ' Hs' (walRestartPostRA a X γw γk γhw γhw2 γnm γds tok Qa o Hs' md) w ∨
        (∃ (c2 : StorContents) (H2 : List StorContents), ⌜c2 :: H2 = walReadsOf Hs'⌝ ∗
          walOpenPost2 cfg a X γw γhw γhw2 tok Qa (o.closedAt md Hs' c2 H2) md w))))

/-- (4(b) A3, run 12) `lensA.hγ` in the store's instance. -/
theorem catchUpStore_hγ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (w : Loc) :
    bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md) w ⊢
      ∃ γs, catchUpPostWg cfg a X γw γk γhw γhw2 γnm γds tok Qa o σ md w γs := by
  unfold bootWalPostG catchUpPostWg
  iintro ⟨%h, %ha, Hok, HP⟩
  iexists h.γ, h
  iframe Hok HP
  ipureintro; exact ⟨ha, rfl⟩

/-- (4(b) A3, run 12; R9-2; #92 (C) route (ii)) `lensA.hsame` in the store's instance, at `Kr := walHistLaws … ∗
isPkgInit ∗ walAreaInv a` (persistent; the last two for case (B)'s `reopenK`, whose WP of `openWALFromSnapshot` takes
them; dropped here): the first disjunct of `catchUpPostWA`. -/
theorem catchUpStore_hsame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents)
    (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Kr : IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) :
    catchUpPostWg cfg a X γw γk γhw γhw2 γnm γds tok Qa o σ md w γs ∗ Kr ⊢
      catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ o.Hs := by
  unfold catchUpPostWg catchUpPostWA bootWalPostG
  iintro ⟨⟨%h, %hh, Hok, HP⟩, -⟩
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists h
  iframe Hok HP
  ipureintro; exact hh.1

/-- (#92 (C) route (ii)) **Code's witness at the restart's first open**: `walRW` with `Pl` (the pre-open stage and the
history holder's laws, `walHistLaws`), which the handle step spends through (open). -/
def walRWB (γw γk γhw γhw2 : GName) (Pl : IProp GF) (o : WalRPh) : IProp GF :=
  iprop(walRW γw γk γhw γhw2 o ∗ Pl)

/-- **The restart store's instance of `bootRestartG.lens`** at the undropped closed phase `o` (`o.w` a saved WAL,
`o.dr = false`), its history's read `σ` with a positive commit (`0 < σ.commit`, the restart contract's
`0 < bootLen ≤ σ.commit`) and `walReadFacts σ`. (#92 (C) route (ii)) Code's witness `walRWB` carries the pre-open stage
`Pc` and the history holder's laws; the handle step opens the slot (`Ns`, disjoint from the store's) around
`walStoreR_handle` with (open), handing it the history, its keep and its synced mark. -/
theorem bootRestartG.lens_storeR (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (hX : walDropStable X) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit)
    (hrf : walReadFacts σ) (hdir : a.dir = cfg.DedicatedWALDir')
    (Ns : Namespace) (cl : Cluster) (i t : w64) (D : backend.Data) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns) :
    bootRestartG.lens (GF := GF) (hG := hG) walStoreN
      (walRWB γw γk γhw γhw2 iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa))
      (walClosedRowsX a X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        walAreaInv a) a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md)) where
  hlent := by
    unfold walRWB
    iintro ⟨#Hst, -⟩
    iapply ((walStoreR_lent a X γw γk γhw γhw2 γnm γds tok).trans
      (srvFilesLent_frameW walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True))
        iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa))) $$ Hst
  hNk := walStoreN_sub_walAuMask
  hrowAt := walClosedRowsX_at a X o σ hσ hc
  hrow := walClosedRowsX_unlF a X o σ hdr hσ
  ho := trivial
  hdrop := walClosedRowsX_drop a X hX o hdr
  hPd := by iintro Hp; iexact Hp
  hnp := fun _ hd => walClosed_newestPair hd
  hstep := by
    intro w qp
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    have ho' : o.drop.w = .made md (c :: (if walNeedsDrop o.Hs then H ++ (c :: H).getLast?.toList else H)) m := by
      simp only [WalRPh.drop, ho, walAbsDrop]
      split <;> simp
    have hrf' : ∀ σ', walRead o.drop.Hs = some σ' → walReadFacts σ' := by
      intro σ' h'
      have : σ' = σ := Option.some.inj (h'.symm.trans hσ)
      subst this; exact hrf
    iintro ⟨⟨#Hst, #Hai⟩, Hw, Hnc, Hwf, Hpur, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
    iunfold walRWB at Hw
    icases Hw with ⟨Hw, HPc, #HL⟩
    ihave #HL2 := HL
    iunfold walHistLaws at HL2
    icases HL2 with ⟨#Hop, -⟩
    imod Hop $$ HPc Hnc with ⟨Hnc, Hq, Hk⟩
    imod walStoreR_handle hStep cfg a X γw γk γhw γhw2 γnm γds tok o.drop md c _ m w qp (⊤ \ ↑Ns) ho' rfl hNs hdir
      hrf' $$ [Hw Hq Hnc Hwf Hpur Hlen Hcp Hpath Hres]
      with ⟨Hnc, %h, %σ', #HS, %hh, Hst', Hg, Hp2, Hkk, HH, Hkeep, Hok, Hcp, Hpath, Hres⟩
    · iframe Hst Hai Hw Hq Hnc Hwf Hpur Hsy Hlen Hao Hcp Hpath Hres
    obtain ⟨ha, hinc, hmd, hmd', hσ', hok⟩ := hh
    have he : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
    subst he
    ihave #Hsy2 : walHSyncedLb h (walRestartHist o.Hs).length $$ []
    · subst ha; unfold walHSyncedLb; rw [hinc]; iexact Hsy
    have hp : h.toWalA = a ∧ walRead (walRestartHist o.Hs) = walRead o.Hs ∧
        walOkFrom (walRestartHist o.Hs).length (walRestartHist o.Hs) := ⟨ha, walRead_restartHist o.Hs, hok⟩
    imod Hk $$ %h %(walRestartHist o.Hs) %hp HS Hkeep HH Hsy2 with HQ
    imodintro
    iframe Hnc Hcp Hpath Hres
    unfold bootWalPostG walRestartPostR
    iexists h
    iframe Hok HS Hst' Hg Hp2 Hkk HQ Hsy2
    ipureintro
    exact ⟨ha, hinc, hmd, hmd'⟩

end lens

end Robust
end EtcdGrove
end Perennial
