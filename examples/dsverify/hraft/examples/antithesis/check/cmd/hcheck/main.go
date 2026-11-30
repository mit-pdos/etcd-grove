//go:build !goose

// Command hcheck checks a stream of hashicorp/raft reports with the Go transcription of
// RaftBinding.tla and prints the verdict as antithesis-fm/tracekit/check/streamcheck.py does
// (ACCEPTED n, REJECTED k, VIOLATED k names, ERROR ...).
//
//	hcheck [-notes] stream.ndjson [CONFIG]
//
// CONFIG names one of the binding's configurations (RaftBinding.cfg, the default,
// RaftBinding5.cfg, RaftBindingNoPV.cfg, RaftBindingNoPV5.cfg; third_party/
// hashicorp-raft-formalized/spec/) or is a path to a .cfg file. -notes also prints the steps' notes
// ("i name", as TraceKit's .progress.notes). Exit status: 0 accepted, 1 rejected or violated, 2
// error.
package main

import (
	"flag"
	"fmt"
	"os"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

func main() {
	notes := flag.Bool("notes", false, "print the steps' notes")
	flag.Parse()
	if flag.NArg() < 1 || flag.NArg() > 2 {
		fmt.Fprintln(os.Stderr, "usage: hcheck [-notes] stream.ndjson [RaftBinding*.cfg]")
		os.Exit(2)
	}
	name := "RaftBinding.cfg"
	if flag.NArg() == 2 {
		name = flag.Arg(1)
	}
	cfg := check.ConfigByName(name)
	if cfg == nil {
		text, err := os.ReadFile(name)
		if err == nil {
			cfg, err = check.ParseCfg(string(text))
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "hcheck: configuration %s: %v\n", name, err)
			os.Exit(2)
		}
	}
	evs, err := ndjson.ReadFile(flag.Arg(0))
	if err != nil {
		fmt.Printf("ERROR %v\n", err)
		os.Exit(2)
	}
	c := check.NewChecker(cfg)
	c.KeepNotes = *notes
	v, c := check.CheckWith(c, evs)
	fmt.Println(v)
	if *notes {
		for _, n := range c.Notes {
			fmt.Printf("%d %s\n", n.I, n.Name)
		}
	}
	switch v.Kind {
	case check.Accepted:
		os.Exit(0)
	case check.Error:
		os.Exit(2)
	}
	os.Exit(1)
}
