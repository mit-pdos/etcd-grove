# Raw data of the pr-nocrash experiment (2026-11-27/28)

- `prs.json`: the 366 open etcd-io/etcd PRs (gh pr list, 2026-11-27), with their files.
- `nocrash-loc.json`, `verified-files.json`: what `etcd_safe_nocrash` verifies at `c123838fbc` (`etc/theorem-loc.py --json`), and the Go files/functions derived from it.
- `fdiff.json`: per candidate PR, the declarations its non-test files change (`../astdiff`), and which are verified functions. `../triage.json` / `../items.json` are the tiers built from it.
- `journals/<run>.jsonl`: the workflow journals; each `result` line is one agent's structured report. Runs: `wf_b4a69a96-5cc` pilot (3 PRs), `wf_ccf229c3-ca7` main (152), `wf_d872359d-65e` follow-up (8 cut off, 4 long), `wf_e969f6f7-254` and `wf_0156d203-f42` (#21401's third and fourth attempts). `results-*.json` are the same reports keyed by PR.
- `tokens-all.jsonl`: token usage per agent, summed from the agent transcripts by `../tokens.py` (one line per agent, `pr` from its prompt).
- `agentmap-full.json`: PR -> agent id in the main run, and whether the agent was forced to return.
- `workflows/`: the workflow scripts (prompts) of each run.
- `vm-logs/`: each agent's log of its VM runs.

`../table.py <runs...>` rebuilds `../table.json`/`../effort.tsv` from these (`JOURNALS=data/journals/ python3 table.py wf_b4a69a96-5cc wf_ccf229c3-ca7 wf_d872359d-65e wf_e969f6f7-254 wf_0156d203-f42`, run from this directory with `items.json`, `triage.json` and `data/tokens-all.jsonl` copied beside it), `../render.py` the README. The agent transcripts themselves (about 255 MB, 31 MB compressed) are not in the repository.
