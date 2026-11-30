//go:build !goose

// Command leanexport writes the differential test's fixtures for the Lean transcription of the
// checker (Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/check/Tla/, run by
// check/testdata/LeanDiff.lean): for each line of the verdicts files given, one JSON object per
// line with the configuration's constants, TLC's verdict, the Go checker's (check.Check) and the
// stream as the Go reader parsed it (check.Event with its Has/Bad bit sets; a field, of the event
// or of its req, resp or an entry, is written only where its value is not the zero value), so
// that the Lean side decodes structure only and runs the same events as the Go.
//
//	leanexport testdata/verdicts.txt testdata/verdicts-fuzz.txt ... > fixtures.ndjson
package main

import (
	"bufio"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

// obj is a JSON object that keeps a field only where its value is not the zero value.
type obj map[string]any

func (o obj) str(k, v string) {
	if v != "" {
		o[k] = v
	}
}

func (o obj) int(k string, v int) {
	if v != 0 {
		o[k] = v
	}
}

func (o obj) uint(k string, v uint32) {
	if v != 0 {
		o[k] = v
	}
}

func (o obj) bool(k string, v bool) {
	if v {
		o[k] = v
	}
}

func (o obj) sub(k string, v obj) {
	if len(v) != 0 {
		o[k] = v
	}
}

func (o obj) entries(k string, es []check.Entry) {
	if len(es) == 0 {
		return
	}
	out := []any{}
	for _, e := range es {
		out = append(out, entry(e))
	}
	o[k] = out
}

func entry(e check.Entry) obj {
	o := obj{}
	o.int("term", e.Term)
	o.str("type", e.Type)
	o.str("value", e.Value)
	return o
}

func req(r check.Req) obj {
	o := obj{}
	o.uint("has", r.Has)
	o.uint("bad", r.Bad)
	o.int("term", r.Term)
	o.int("lastLogIndex", r.LastLogIndex)
	o.int("lastLogTerm", r.LastLogTerm)
	o.int("prevLogIndex", r.PrevLogIndex)
	o.int("prevLogTerm", r.PrevLogTerm)
	o.entries("entries", r.Entries)
	o.int("commit", r.Commit)
	o.int("index", r.Index)
	o.int("lastTerm", r.LastTerm)
	return o
}

func resp(r check.Resp) obj {
	o := obj{}
	o.uint("has", r.Has)
	o.uint("bad", r.Bad)
	o.bool("granted", r.Granted)
	o.bool("success", r.Success)
	o.int("term", r.Term)
	return o
}

func event(ev *check.Event) obj {
	o := obj{}
	o.uint("has", ev.Has)
	o.uint("bad", ev.Bad)
	o.str("e", ev.E)
	o.str("node", ev.Node)
	o.int("term", ev.Term)
	o.int("voteTerm", ev.VoteTerm)
	o.str("voteFor", ev.VoteFor)
	o.int("lastIndex", ev.LastIndex)
	o.int("lastTerm", ev.LastTerm)
	o.int("snapIndex", ev.SnapIndex)
	o.int("snapTerm", ev.SnapTerm)
	o.int("firstIndex", ev.FirstIndex)
	o.str("key", ev.Key)
	v := obj{}
	v.bool("isStr", ev.Value.IsStr)
	v.str("str", ev.Value.Str)
	v.int("int", ev.Value.Int)
	o.sub("value", v)
	o.int("first", ev.First)
	o.entries("entries", ev.Entries)
	o.int("from", ev.From)
	o.int("to", ev.To)
	o.str("role", ev.Role)
	o.str("kind", ev.Kind)
	o.str("peer", ev.Peer)
	o.str("src", ev.Src)
	o.sub("req", req(ev.Req))
	o.sub("resp", resp(ev.Resp))
	o.int("commit", ev.Commit)
	o.int("index", ev.Index)
	o.sub("entry", entry(ev.Entry))
	return o
}

// readLines reads a stream's non-blank lines (gzipped if .gz), as diff_test.go.
func readLines(path string) ([]string, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var r io.Reader = f
	if strings.HasSuffix(path, ".gz") {
		z, err := gzip.NewReader(f)
		if err != nil {
			return nil, err
		}
		r = z
	}
	var out []string
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	for sc.Scan() {
		if strings.TrimSpace(sc.Text()) != "" {
			out = append(out, sc.Text())
		}
	}
	return out, sc.Err()
}

// patch is a fuzz fixture (gen-fuzz.py): the stream (src[:A] + Mid + src[B:C])[:N].
type patch struct {
	Src     string
	A, B, C int
	Mid     []string
	N       int
}

var srcLines = map[string][]string{}

// streamLines is a fixture's lines: a stream file, or a patch of a recorded one (.json), as
// diff_test.go.
func streamLines(path string) ([]string, error) {
	if !strings.HasSuffix(path, ".json") {
		return readLines(path)
	}
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var p patch
	if err := json.Unmarshal(text, &p); err != nil {
		return nil, err
	}
	src := filepath.Join(filepath.Dir(filepath.Dir(path)), p.Src)
	o, ok := srcLines[src]
	if !ok {
		if o, err = readLines(src); err != nil {
			return nil, err
		}
		srcLines[src] = o
	}
	if p.A > len(o) || p.B > p.C || p.C > len(o) {
		return nil, fmt.Errorf("%s: patch outside %s", path, src)
	}
	var out []string
	out = append(out, o[:p.A]...)
	out = append(out, p.Mid...)
	out = append(out, o[p.B:p.C]...)
	if p.N < len(out) {
		out = out[:p.N]
	}
	return out, nil
}

func parseStream(path string) ([]*check.Event, error) {
	lines, err := streamLines(path)
	if err != nil {
		return nil, err
	}
	var evs []*check.Event
	for k, l := range lines {
		ev, err := ndjson.Parse([]byte(l))
		if err != nil {
			return nil, fmt.Errorf("%s line %d: %v", path, k+1, err)
		}
		evs = append(evs, ev)
	}
	return evs, nil
}

func nn(s []string) []string {
	if s == nil {
		return []string{}
	}
	return s
}

func main() {
	enc := json.NewEncoder(os.Stdout)
	for _, vf := range os.Args[1:] {
		f, err := os.Open(vf)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		sc := bufio.NewScanner(f)
		sc.Buffer(make([]byte, 1<<20), 1<<20)
		for sc.Scan() {
			fs := strings.SplitN(sc.Text(), " ", 5)
			if len(fs) < 5 {
				continue
			}
			cfg := check.ConfigByName(fs[2])
			if cfg == nil {
				fmt.Fprintln(os.Stderr, "unknown configuration", fs[2])
				os.Exit(2)
			}
			path := filepath.Join(filepath.Dir(vf), fs[1])
			evs, err := parseStream(path)
			if err != nil {
				fmt.Fprintln(os.Stderr, path, err)
				os.Exit(2)
			}
			gov := check.Check(cfg, evs)
			out := []any{}
			for _, ev := range evs {
				out = append(out, event(ev))
			}
			kind := []string{"ACCEPTED", "REJECTED", "VIOLATED", "ERROR"}[gov.Kind]
			if err := enc.Encode(map[string]any{"source": fs[0], "file": fs[1], "cfg": fs[2],
				"tlc": fs[4], "go": map[string]any{"kind": kind, "k": gov.K, "names": nn(gov.Names)},
				"events": out}); err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(2)
			}
		}
		f.Close()
	}
}
