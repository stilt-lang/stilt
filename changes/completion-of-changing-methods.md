kind: fix

Editors now complete the methods that change their receiver, as `xs.push` and `xs.pop`, where the receiver can be modified. They were never offered before.
