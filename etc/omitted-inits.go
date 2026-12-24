// Command omitted-inits lists what Go runs at each package's initialization, for etc/omitted-inits.py:
// from standard input, one line per package, `import path<TAB>directory<TAB>file ...` (go list's GoFiles),
// it prints JSON, package -> [{name, file, line}] in file order, one entry per variable with an
// initializer (`_` included) and per `init` function (`init.0`, `init.1`, ... in file order).
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
)

type item struct {
	Name string `json:"name"`
	File string `json:"file"`
	Line int    `json:"line"`
}

func main() {
	res := map[string][]item{}
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(nil, 1<<24)
	for in.Scan() {
		f := strings.Split(in.Text(), "\t")
		items, inits := []item{}, 0
		for _, name := range strings.Fields(f[2]) {
			fset := token.NewFileSet()
			file, err := parser.ParseFile(fset, filepath.Join(f[1], name), nil, parser.SkipObjectResolution)
			if err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
			add := func(n string, p token.Pos) {
				items = append(items, item{n, name, fset.PositionFor(p, false).Line})
			}
			for _, d := range file.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if d.Recv == nil && d.Name.Name == "init" {
						add(fmt.Sprintf("init.%d", inits), d.Pos())
						inits++
					}
				case *ast.GenDecl:
					for _, s := range d.Specs {
						if v, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR && len(v.Values) > 0 {
							for _, n := range v.Names {
								add(n.Name, n.Pos())
							}
						}
					}
				}
			}
		}
		res[f[0]] = items
	}
	if err := in.Err(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	json.NewEncoder(os.Stdout).Encode(res)
}
