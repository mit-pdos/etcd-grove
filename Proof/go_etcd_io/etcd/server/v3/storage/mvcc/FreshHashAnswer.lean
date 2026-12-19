/- Interpret the digest and revisions returned by unsafeHashByRev at
the sample used to select the keep set and the bucket cut. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashAnswer
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionHash
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CmpJob

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts]

/-- Interpret the concrete visitor result once the read lock has justified
the exact byte sequence for the sampled history. -/
theorem hashAnswerAt.of_walk {L : Log} {es : List (GoString × GoString)} {c r req cur : w64}
    {kh : KeyValueHash} {A : GMap Revision Unit} {b : Bool}
    (hb : LogB L)
    (hcur : sint.Z cur = (L.length : Int) - 1) (hpos : 1 ≤ sint.Z cur)
    (hsel : r = if req = W64 0 then cur else req)
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r) (hr : sint.Z r ≤ sint.Z cur)
    (hkeep : hashKeepIs A b (hashKeep L (sint.Z c) (sint.Z r)) (hashFilt L (sint.Z c) (sint.Z r)))
    (hkc : kh.CompactRevision' = c) (hkr : kh.Revision' = r)
    (h : kvHasher) (hpc : h.compactRevision' = c) (hpr : h.revision' = r) (hf : h.exactKeep' = b)
    (hd : kh.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
      ((go!"key" : List w8) ++ kvHashBytes h A es))
    (hwalk : ∀ (h : kvHasher) (A : GMap Revision Unit),
      kvHashParams h A (sint.Z c) (sint.Z r) (hashKeep L (sint.Z c) (sint.Z r))
        (hashFilt L (sint.Z c) (sint.Z r)) →
      _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A es) =
        hashOfLog L (sint.Z c) (sint.Z r)) :
    hashAnswerAt L (sint.Z c) req kh cur := by
  subst b
  have hrl : sint.Z r < L.length := by omega
  have hp := hkeep.params hpc hpr hb hcr hrl
  refine ⟨hb, .inr ⟨?_, ?_⟩⟩
  · unfold hashAtLog
    rw [hkc, hkr, hd, hwalk h A hp]
    exact ⟨hc, hcr, hrl, Int.le_refl _, rfl⟩
  · rw [hkc, hkr, hsel]
    split
    · exact ⟨rfl, hpos, hcur, rfl⟩
    · exact ⟨rfl, by omega⟩

/-- The fresh read can answer any nonnegative in-range request. The
server supplies the initial revision bound through reachability. -/
theorem hashAnswerAt.of_published {L : Log} {es : List (GoString × GoString)} {c : Int}
    {req cur : w64} {kh : KeyValueHash} {A : GMap Revision Unit} {h : kvHasher}
    (hb : LogB L) (hc : -1 ≤ c) (hcl : c < L.length)
    (hcur : sint.Z cur = (L.length : Int) - 1)
    (hsel : kh.Revision' = if req = W64 0 then cur else req)
    (hkc : kh.CompactRevision' = W64 c)
    (hkeep : 0 ≤ sint.Z req → c ≤ sint.Z kh.Revision' ∧ sint.Z kh.Revision' < L.length ∧
      hashKeepIs A h.exactKeep' (hashKeep L c (sint.Z kh.Revision')) (hashFilt L c (sint.Z kh.Revision')))
    (hpc : h.compactRevision' = kh.CompactRevision') (hpr : h.revision' = kh.Revision')
    (hd : kh.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
      ((go!"key" : List w8) ++ kvHashBytes h A es))
    (hwalk : let r := sint.Z (if req = W64 0 then cur else req)
             c ≤ r → r < L.length → ∀ (h : kvHasher) (A : GMap Revision Unit),
               kvHashParams h A c r (hashKeep L c r) (hashFilt L c r) →
               _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A es) =
                 hashOfLog L c r)
    (hlen : 2 ≤ L.length) : hashAnswerAt L c req kh cur := by
  by_cases hn : sint.Z req < 0
  · exact ⟨hb, .inl hn⟩
  obtain ⟨hcr, hr, hk⟩ := hkeep (by omega)
  dsimp only at hwalk
  rw [← hsel] at hwalk
  have hcz : sint.Z (W64 c) = c := by have := hb.1; word
  rw [← hcz] at hcr hk hwalk ⊢
  exact hashAnswerAt.of_walk hb hcur (by omega) hsel (by omega) hcr (by omega)
    hk hkc rfl h (hpc.trans hkc) hpr rfl hd (hwalk hcr hr)

/-- The walk need only see a permitted cut at the sampled compaction
revision. No global assumption about completion of compaction is needed. -/
theorem hashAnswerAt.fresh {L : Log} {es : List KvEnt} {c r req cur : w64}
    {kh : KeyValueHash} {A : GMap Revision Unit} {b : Bool}
    (hb : LogB L) (hw : LogWf L) (hcut : entsCutAt L (sint.Z c) es)
    (hcur : sint.Z cur = (L.length : Int) - 1) (hpos : 1 ≤ sint.Z cur)
    (hsel : r = if req = W64 0 then cur else req)
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r) (hr : sint.Z r ≤ sint.Z cur)
    (hkeep : hashKeepIs A b (hashKeep L (sint.Z c) (sint.Z r)) (hashFilt L (sint.Z c) (sint.Z r)))
    (hkc : kh.CompactRevision' = c) (hkr : kh.Revision' = r)
    (h : kvHasher) (hpc : h.compactRevision' = c) (hpr : h.revision' = r) (hf : h.exactKeep' = b)
    (hd : kh.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
      ((go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair))) :
    hashAnswerAt L (sint.Z c) req kh cur := by
  apply hashAnswerAt.of_walk hb hcur hpos hsel hc hcr hr hkeep hkc hkr h hpc hpr hf hd
  intro hv K hp
  exact kvHashBytes_hashOfLog hp hw hb hc hcr (by omega) hcut

open Iris Iris.BI Iris.ProofMode

section walk

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The compaction bound is held until the walk starts. A missing key
carries a certificate for some compaction at or below that bound, possibly
on a different prefix of the same history. -/
theorem snapThin_hashCoverage (γ : StoreNames) (q : Qp) (L : Log) (m : Bucket)
    (c r : Int) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length) (hne : L ≠ []) :
    crevUB (GF := GF) γ.idx q c ∗ snapThin (bucketMap L) m (delKey γ) ∗ idxCert γ.idx L ⊢
      crevUB γ.idx q c ∗ ⌜∀ e ∈ logEnts L 0 L.length,
        hashWrites c r (hashKeep L c r) (hashFilt L c r) e → m.lookup e.pair.1 = some e.pair.2⌝ := by
  iintro ⟨Hu, Hth, #Hcert⟩
  iunfold snapThin at Hth
  icases Hth with ⟨%Hsub, #Hdel⟩
  by_cases hall : ∀ e ∈ logEnts L 0 L.length,
      hashWrites c r (hashKeep L c r) (hashFilt L c r) e → m.lookup e.pair.1 = some e.pair.2
  · iframe Hu; ipureintro; exact hall
  iexfalso
  have hex : ∃ e ∈ logEnts L 0 L.length,
      hashWrites c r (hashKeep L c r) (hashFilt L c r) e ∧ m.lookup e.pair.1 ≠ some e.pair.2 :=
    Classical.byContradiction fun hn => hall fun e he hw =>
      Classical.byContradiction fun hmiss => hn ⟨e, he, hw, hmiss⟩
  obtain ⟨e, he, hw, hmiss⟩ := hex
  ihave #Hcert0 := Hcert
  iunfold idxCert at Hcert0
  icases Hcert0 with ⟨-, %Hwf, -, -⟩
  obtain ⟨hwf, hb⟩ := Hwf
  have hk : (bucketMap L).lookup e.pair.1 = some e.pair.2 := by
    apply (bucketMap_lookup_iff L hb.1 hb.2 _ _).mpr
    rw [bucketOf_logEnts]
    exact List.mem_map_of_mem he
  have hn : m.lookup e.pair.1 = none := by
    cases h : m.lookup e.pair.1 with
    | none => rfl
    | some v =>
      have hv := Hsub _ _ h
      rw [hk] at hv
      cases hv
      exact (hmiss h).elim
  have hkn := And.intro hk hn
  ihave #Hd := Hdel $$ %e.pair.1 %e.pair.2 %hkn
  iunfold delKey at Hd
  icases Hd with ⟨%d, %L', #Hlb, #Hcert', %Hkd⟩
  obtain ⟨hd, hkd⟩ := Hkd
  ihave %Hdc := crevUB_lb γ.idx q c d hc hd $$ Hu Hlb
  ihave %Hpre := idxCert_prefix γ.idx L' L $$ [$Hcert' $Hcert]
  iunfold idxCert at Hcert'
  icases Hcert' with ⟨-, %Hwf', -, -⟩
  ipureintro
  have hdL := (snap.KeyDel_conv Hpre Hwf'.2 hb hd hkd.1 (by omega) _).mp hkd
  exact keyDel_not_hashWrites kiKeepAvail_holds L c r (LogWf.of_wf' hwf hne)
    hb hc hcr hr e he (snap.KeyDel_mono hb hd Hdc (by omega) hdL) hw

/-- Match a held visitor to any certified extension of the sample. The
compaction and bucket shares can be returned before the visitor runs. -/
theorem keyWalkView.hash (γ : StoreNames) (q qc : Qp) (L more : Log)
    (c r : Int) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length) (hne : L ≠ [])
    (Tok : IProp GF) (es : List (GoString × GoString)) :
    keyWalkView (bucketView γ) (delKey γ) Tok es ∗ Tok ∗
      bucketViewL γ q (L ++ more) ∗ idxCert γ.idx (L ++ more) ∗ crevUB γ.idx qc c ⊢
    ◇ (Tok ∗ bucketViewL γ q (L ++ more) ∗ crevUB γ.idx qc c ∗
      ⌜∀ (h : kvHasher) (A : GMap Revision Unit),
        kvHashParams h A c r (hashKeep L c r) (hashFilt L c r) →
        _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A es) =
          hashOfLog L c r⌝) := by
  iintro ⟨#Hw, Ht, Hv, #Hcert, Hu⟩
  iunfold keyWalkView at Hw
  iunfold bucketViewL at Hv
  icases Hv with ⟨%m, Hv, #Hbl⟩
  icases Hw $$ %q %m [$Ht $Hv] with ⟨Ht, Hv, %phys, Hth, %He⟩
  imod Hth
  imodintro
  ihave #Hthin := snapThin_trans (bucketMap (L ++ more)) m phys (delKey γ) $$ [Hth]
  · isplitl []
    · iapply bucketLog_thin; iexact Hbl
    iexact Hth
  have hr' : r < (L ++ more).length := by rw [List.length_append]; omega
  have hne' : L ++ more ≠ [] := by simp [hne]
  icases snapThin_hashCoverage γ qc (L ++ more) phys c r hc hcr hr' hne'
    $$ [$Hu $Hthin $Hcert] with ⟨Hu, %Hcover⟩
  iframe Ht Hu
  isplitl [Hv]
  · iunfold bucketViewL; iexists m; iframe Hv Hbl
  iunfold snapThin at Hthin
  icases Hthin with ⟨%Hsub, -⟩
  iunfold idxCert at Hcert
  icases Hcert with ⟨-, %Hwf, -, -⟩
  ipureintro
  obtain ⟨hsort, hmem⟩ := He
  have hb : LogB (L ++ more) := Hwf.2
  intro h A hp
  rw [← hashPrefix_holds L more c r hb hc hcr hr]
  apply hashWalk_hash _ (List.pairwise_map.mpr hsort) _ hb
  · obtain ⟨hpc, hpr, hbc, hbr, hkeep⟩ := hp
    exact ⟨hpc, hpr, hbc, hbr, hkeep.append hb hc hcr hr⟩
  · rintro ⟨k,v⟩ hkv
    exact (bucketMap_lookup_iff _ hb.1 hb.2 k v).mp (Hsub k v ((hmem k v).mp hkv))
  · intro e he hw
    exact (hmem _ _).mpr (Hcover e he hw)

/-- The publication lower bound was obtained before revMu.RUnlock.
Open the invariant only after tx.RLock, while s.mu still bounds
compaction. Return the pure hash equation before either lock is released. -/
theorem published.hash (γ : StoreNames) (qc : Qp) (L : Log) (c r : Int)
    (hc : -1 ≤ c) (hne : L ≠ [])
    (Tok : IProp GF) (es : List (GoString × GoString)) :
    published γ L ∗ keyWalkView (bucketView γ) (delKey γ) Tok es ∗ Tok ∗ crevUB γ.idx qc c ⊢
    |={⊤}=> Tok ∗ crevUB γ.idx qc c ∗
      ⌜c ≤ r → r < L.length → ∀ (h : kvHasher) (A : GMap Revision Unit),
        kvHashParams h A c r (hashKeep L c r) (hashFilt L c r) →
        _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A es) =
          hashOfLog L c r⌝ := by
  iintro ⟨#Hpub, #Hw, Ht, Hu⟩
  by_cases h : c ≤ r ∧ r < L.length
  · iunfold published at Hpub
    icases Hpub with ⟨%g, #Hlb, #Hi⟩
    imod inv_acc (E := ⊤) (N := publicationN) (P := publicationBody (GF := GF) γ g)
      CoPset.subseteq_top $$ Hi with ⟨Hb, Hclose⟩
    iunfold publicationBody at Hb
    imod Hb
    icases Hb with ⟨%L', Ha, #Hcert, Hv⟩
    ihave %Hp := mono_list_auth_lb_valid g 1 L' L $$ Ha Hlb
    obtain ⟨more, rfl⟩ := Hp.2
    imod keyWalkView.hash γ _ qc L more c r hc h.1 h.2 hne Tok es
      $$ [$Hw $Ht $Hv $Hcert $Hu] with ⟨Ht, Hv, Hu, %Heq⟩
    imod Hclose $$ [Ha Hv] with -
    · inext
      iunfold publicationBody
      iexists (L ++ more)
      iframe Ha Hv Hcert
    imodintro
    iframe Ht Hu
    ipureintro; exact fun _ _ => Heq
  · imodintro; iframe Ht Hu
    ipureintro; exact fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim

end walk

end Perennial.EtcdGrove.mvcc

end
