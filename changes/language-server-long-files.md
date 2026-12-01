kind: fix

The language server answers about long files as quickly as about short ones: the outline, the folds, the inlay hints, the diagnostics and the other answers that hold many places of a file read it once, rather than once a place, so a file of 10,000 lines no longer takes most of a second to outline.
