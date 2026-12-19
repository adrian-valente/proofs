---
name: lean-latex-companion
description: Create a rigorous, pedagogical LaTeX companion to a Lean 4/Mathlib formalization, with a compiled PDF, fixed-permalink source links, and an explicit account of what is and is not formalized. Use when asked to document a Lean proof as a paper, add declaration-level hyperlinks, or reproduce the Cybenko LaTeX companion.
---

# Lean LaTeX companion

Use this skill to turn a Lean formalization into a self-contained mathematical
document that a researcher can read without opening the Lean files. The PDF
should explain the mathematics, while its links should let a reader inspect the
exact formal declarations and proof blocks.

This is normally a documentation-only task. Do not change Lean proofs, theorem
statements, or project dependencies unless the user separately asks for that.

The worked example in this repository is
[`cybenko_approximation_1989/latex/`](../../cybenko_approximation_1989/latex/).
Use its structure and verification standard, but derive all statements, names,
and line ranges from the target project rather than copying its mathematics.

## Required outcome

Create, inside the target project, a `latex/` directory containing:

- a master `.tex` file and focused section files;
- a compiled PDF when the user requests one;
- numbered statements for the principal results;
- links to the Lean source for every substantial definition, theorem, and proof
  ingredient;
- a final scope section distinguishing formalized, partially formalized, and
  unformalized paper results;
- build instructions in the project README.

The prose must be intelligible on its own. Do not merely transcribe Lean code,
narrate the agent's process, or fill the document with generic praise and
filler.

## Workflow

### 1. Establish the source of truth

1. Locate the paper, project root, README, Lean modules, and build instructions.
   Read the actual declarations and imports; do not infer formalization status
   from filenames or paper section numbers.
2. Record the exact source revision with `git rev-parse HEAD`. Source links must
   use a full commit SHA, not a moving branch name. If the Lean worktree has
   uncommitted changes, do not present links to them as permanent; ask how to
   handle the revision before generating permalinks.
3. Run the project's documented Lean build. Inspect any failures before writing
   claims about the formalization.
4. Search the Lean sources for `sorry`, `admit`, custom `axiom`, `unsafe`, and
   similar placeholders. Inspect the hits rather than relying only on a grep
   count. For the principal theorems, use `#print axioms` where practical and
   record any nonstandard axioms.
5. Make a claim map with these columns: paper result, formal declaration,
   status, and differences. Include hypotheses, conclusions, definitions, and
   important helper lemmas. Note stronger or weaker formal statements and any
   repaired proof steps explicitly.

### 2. Plan and write the mathematics

Organize the document as a mathematical paper, not a code listing:

1. introduction, notation, and scope;
2. definitions and preliminary lemmas with motivation;
3. numbered main statements followed by structured proofs;
4. formal proof differences and repairs, where applicable;
5. formalized/unformalized scope and verification notes.

For each important argument, explain the mathematical idea before the technical
steps. State assumptions at the point where they are used. Keep Lean-specific
correspondence in short remarks or display boxes so that it supports rather
than replaces the proof.

Do not overclaim. In particular, distinguish:

- a paper statement from a stronger or weaker formal statement;
- a theorem proved in Lean from one only discussed in the document;
- a definition in the project from an external Mathlib declaration;
- a repair of a paper argument from a literal transcription of that argument.

### 3. Add precise source links

Use repository-relative paths and anchors of the form `#Lstart-Lend`. Project
declaration links should cover the exact declaration extent, including its proof
where relevant, without spilling into the next declaration or section marker.
Use coherent subranges for large proofs when that makes the reference clearer.

For an external declaration, either link to its pinned upstream source or mark
it visibly as external and link to the exact project usage site. Never present a
project usage line as though it were the external declaration itself. Document
whichever convention the document uses.

A suitable preamble pattern is below. Replace the placeholders and adapt the
path convention to the target repository:

```latex
\usepackage{xcolor}
\usepackage{xstring}
\usepackage[colorlinks=true,breaklinks=true]{hyperref}

\newcommand{\leancodesha}{FULL_COMMIT_SHA}
\newcommand{\leanurl}[2]{https://github.com/OWNER/REPO/blob/\leancodesha/#1\#L#2}
\newcommand{\code}[1]{\texttt{\footnotesize\StrSubstitute{\detokenize{#1}}{\string_}{\_\allowbreak}}}
\newcommand{\leanref}[3]{\href{\leanurl{#2}{#3}}{\code{#1}}}
\newcommand{\externalref}[3]{{\color{gray!55!black}\footnotesize[External] }\leanref{#1}{#2}{#3}}
```

Here the second argument is a repository-relative `.lean` path and the third is
an anchor such as `60-L62`. The `\code` macro deliberately permits breaks after
underscores rather than arbitrary mid-word breaks. Do not use a URL-only
printing macro that makes long identifiers unreadable.

Generate or check line ranges against the pinned source. Never invent a
declaration, line number, or permalink.

### 4. Build the document

Discover the available TeX engine; Tectonic is a convenient reproducible choice
when already available. It resolves required packages and reruns TeX when
needed. The reference build used the installed binary at
`$HOME/.local/bin/tectonic`; using `tectonic` from `PATH` is equivalent. From
the repository root, the Cybenko command was:

```bash
cd cybenko_approximation_1989/latex
"$HOME/.local/bin/tectonic" cybenko-proof.tex
```

For another document, substitute its directory and master filename. For an
isolated template or macro test, use a temporary output directory so that
auxiliary files stay out of the repository. The skill template was tested with:

```bash
"$HOME/.local/bin/tectonic" \
  --outdir /tmp/lean-latex-skill-build \
  /tmp/lean-latex-skill-test.tex
```

Resolve every error and inspect warnings. In particular, check overfull boxes,
undefined references, broken tables, and identifier wrapping. Keep the source
and PDF synchronized: after the final source edit, rebuild the PDF and repeat
the link audit.

Commit the PDF when the user requested a compiled artifact. Do not commit TeX
intermediates such as `.aux`, `.log`, `.out`, `.toc`, `.xdv`, `.fls`, or
`.fdb_latexmk` files.

### 5. Audit links and rendering

Before delivery, perform all of these checks:

- Parse every source-reference macro and verify its commit, file, anchor, and
  line bounds against the pinned revision.
- Verify that each project reference contains the named declaration and has the
  intended exact extent. Verify each external reference against its declared
  usage-site or upstream convention.
- Extract the compiled PDF's URI annotations and compare them with the source
  references. There must be no stale, missing, or extra source links.
- Check that internal `\ref`/`\label` references and PDF destinations resolve.
- Render representative pages, including the scope table and the pages with the
  longest identifiers. Look for clipping, overlap, mid-word breaks, and
  unreadable tables.
- Run `git diff --check` and inspect `git status` so that only intended sources,
  documentation, and requested PDF artifacts are included.

## Definition of done

The task is complete only when the document is mathematically accurate and
readable, its scope claims match the Lean source, every substantial formal
ingredient is linked, the PDF is current, and the audits above pass. Report any
unformalized result or unverifiable claim explicitly instead of hiding it in
prose.
