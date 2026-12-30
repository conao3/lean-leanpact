import type { ExampleId } from "./examples.ts"
import type { Change, Outcome, Verdict } from "./report.ts"

export const LANGS = ["en", "ja"] as const
export type Lang = (typeof LANGS)[number]

const en = {
  title: "JSON Schema Diff and Breaking Change Checker | leanpact",
  description:
    "Compare two JSON Schemas online and check backward compatibility. For a breaking change, get a JSON value that the old schema accepts and the new one rejects.",
  heading: "JSON Schema Diff and Breaking Change Checker",
  lead: "Paste an old and a new JSON Schema. If the change breaks backward compatibility, you get a JSON value that used to pass and is now rejected.",
  privacy: "The comparison runs in your browser. Your schemas are not uploaded.",
  adLabel: "Advertisements",
  langNav: "Language",
  source: "Source code on GitHub",
  tool: "Compare two schemas",
  tryLabel: "Examples",
  before: "Old schema",
  after: "New schema",
  swap: "Swap",
  copy: "Copy",
  copied: "Copied",
  retry: "Try again",
  running: "Comparing",
  failed: "The comparison did not finish",
  failedHint:
    "It ran for more than 15 seconds or could not start. Try again or use smaller schemas.",
  tooLong: "This page accepts up to 64 KB per schema. Use the command below for larger files.",
  verdict: {
    compatible: "Backward compatible",
    incompatible: "Breaking change",
    unknown: "Could not decide",
    error: "Check the input",
  } satisfies Record<Verdict, string>,
  forward: {
    compatible: "The new schema accepts every value that the old schema accepts.",
    incompatible: "The old schema accepts this value and the new schema rejects it.",
    unknown: "",
    error: "",
  } satisfies Record<Verdict, string>,
  reverseHeading: "New values against the old schema",
  reverseNote: "Read this direction when the schema describes data you send, such as a response.",
  reverse: {
    compatible: "The old schema accepts every value that the new schema accepts.",
    incompatible: "The new schema accepts this value and the old schema rejects it.",
    unknown: "This direction could not be decided.",
    error: "",
  } satisfies Record<Verdict, string>,
  change: {
    equivalent: "Same values",
    widened: "Accepts more values",
    narrowed: "Accepts fewer values",
    incomparable: "Gains and loses values",
    different: "Different",
    unknown: "Undecided",
    error: "",
  } satisfies Record<Change, string>,
  reasonCode: {
    "unsupported-keyword": "A schema uses a keyword or pattern that this checker does not support.",
    reference: "A $ref could not be resolved, or a recursive schema could not be compared.",
    "resource-limit": "The schema is too large or too deeply nested to compare here.",
    "witness-serialization":
      "The checker found a possible example, but could not write it as JSON and confirm it.",
    inconclusive: "The checker found neither a proof nor a value that shows a difference.",
  } satisfies Record<NonNullable<Outcome["reasonCode"]>, string>,
  rule: "Rejected by",
  at: "At",
  root: "(whole value)",
  expected: "Schema",
  actual: "Value",
  tableHeading: "Which JSON Schema changes are breaking?",
  tableLead:
    "A change is backward compatible when every value that was valid stays valid. Select Compare to load the two schemas above.",
  columns: { change: "Change", result: "Result", value: "Value that stops passing" },
  open: "Compare",
  examples: {
    optional: "Add an optional property with a type",
    minimum: "Raise a minimum",
    required: "Make a property required",
    closed: "Set additionalProperties to false",
    enumRemoved: "Remove an enum value",
    enumAdded: "Add an enum value",
    relaxed: "Make a required property optional",
    respelled: "Write the same range another way",
  } satisfies Record<ExampleId, string>,
  tableNote:
    "Adding an optional property is easy to overlook. If the old schema allows extra properties, a client may already send that name with a value of another type.",
  ciHeading: "Check schemas in CI",
  ciLead:
    "The same checker is available as a command. It exits with 0 when the change is compatible, 1 when it is breaking, 2 when it cannot decide, and 3 for invalid input.",
  ciLinks: {
    action: "GitHub Action and packages",
    openapi: "Compare OpenAPI documents",
  },
  limitsHeading: "What the checker supports",
  limits: [
    "Schemas are read as JSON Schema Draft 2020-12. A $schema that names another draft is reported as unsupported.",
    "Local $ref, $defs, allOf, anyOf, oneOf, not, if, and nested objects and arrays are supported. URLs in $ref are not fetched.",
    "format is an annotation by default in Draft 2020-12, so changing it does not affect the result.",
    "When the checker cannot decide, it says so. It does not report an undecided change as compatible.",
  ],
  limitsLink: "Supported keywords",
  proof:
    "The comparison is written in Lean 4, with a proof that its compatible and breaking results are correct for the supported keywords. Reading the JSON text and interpreting its keywords are outside the proof.",
  footer: {
    bio: "Software engineer building backend services, web apps, and open-source tools.",
    nav: "Author links",
    blog: "Blog (Conao3 Notes)",
    portfolio: "Portfolio",
    portfolioHref: "https://s.conao3.com/en/portfolio/",
    tools: "Other tools",
    contributions: "OSS contributions",
    contributionsHref: "https://s.conao3.com/en/contributions/",
    article: "leanpact: Prove JSON Schema Backward Compatibility in Lean 4",
    articleHref: "https://s.conao3.com/blog/2026/1b434c",
    articleSummary: "How the checker works, and how it compares with oasdiff and jsoncompat.",
    spec: "JSON Schema Draft 2020-12",
    privacy: "Privacy Policy",
    privacyHref: "https://s.conao3.com/en/privacy/",
  },
}

export type Copy = typeof en

const ja: Copy = {
  title: "JSON Schema 互換性チェックと差分比較 | leanpact",
  description:
    "2 つの JSON Schema をブラウザで比較し、変更に後方互換性があるかを判定します。破壊的変更の場合は、旧スキーマで通り新スキーマで拒否される JSON の例を表示します。",
  heading: "JSON Schema 互換性チェック",
  lead: "変更前と変更後の JSON Schema を貼り付けると、後方互換性があるかを判定します。破壊的変更の場合は、これまで通っていたのに拒否される JSON の例を表示します。",
  privacy: "比較はブラウザ内で実行します。スキーマは送信されません。",
  adLabel: "広告",
  langNav: "言語",
  source: "GitHub のソースコード",
  tool: "2 つのスキーマを比較",
  tryLabel: "例",
  before: "変更前のスキーマ",
  after: "変更後のスキーマ",
  swap: "入れ替え",
  copy: "コピー",
  copied: "コピーしました",
  retry: "再実行",
  running: "比較中",
  failed: "比較を完了できませんでした",
  failedHint:
    "15 秒以内に終わらなかったか、起動できませんでした。再実行するか、スキーマを小さくしてください。",
  tooLong:
    "このページで扱えるのは 1 スキーマあたり 64 KB までです。大きいファイルには下のコマンドを使ってください。",
  verdict: {
    compatible: "後方互換性あり",
    incompatible: "破壊的変更",
    unknown: "判定できません",
    error: "入力を確認してください",
  },
  forward: {
    compatible: "変更前のスキーマで通る値は、変更後のスキーマでもすべて通ります。",
    incompatible: "この値は変更前のスキーマで通り、変更後のスキーマで拒否されます。",
    unknown: "",
    error: "",
  },
  reverseHeading: "新しい値を変更前のスキーマで検証した場合",
  reverseNote: "レスポンスなど、自分が送るデータのスキーマではこの向きを確認します。",
  reverse: {
    compatible: "変更後のスキーマで通る値は、変更前のスキーマでもすべて通ります。",
    incompatible: "この値は変更後のスキーマで通り、変更前のスキーマで拒否されます。",
    unknown: "この向きは判定できません。",
    error: "",
  },
  change: {
    equivalent: "通る値は同じ",
    widened: "通る値が増加",
    narrowed: "通る値が減少",
    incomparable: "通る値が増減",
    different: "差分あり",
    unknown: "未判定",
    error: "",
  },
  reasonCode: {
    "unsupported-keyword":
      "このチェッカーが対応していないキーワードまたは正規表現が使われています。",
    reference: "$ref を解決できないか、再帰的なスキーマを比較できませんでした。",
    "resource-limit": "スキーマが大きすぎるか、入れ子が深すぎるため比較できません。",
    "witness-serialization":
      "差分を示す値の候補は見つかりましたが、JSON として書き出して確認できませんでした。",
    inconclusive: "互換性の証明も、差分を示す値も見つかりませんでした。",
  },
  rule: "拒否した箇所",
  at: "値の位置",
  root: "(値全体)",
  expected: "スキーマの指定",
  actual: "実際の値",
  tableHeading: "破壊的変更になる JSON Schema の変更",
  tableLead:
    "これまで有効だった値がすべて有効なままなら、その変更には後方互換性があります。「比較する」を押すと、2 つのスキーマが上の入力欄に表示されます。",
  columns: { change: "変更", result: "判定", value: "通らなくなる値" },
  open: "比較する",
  examples: {
    optional: "型を指定した任意プロパティを追加",
    minimum: "minimum を引き上げ",
    required: "プロパティを必須に変更",
    closed: "additionalProperties を false に変更",
    enumRemoved: "enum の値を削除",
    enumAdded: "enum の値を追加",
    relaxed: "必須プロパティを任意に変更",
    respelled: "同じ範囲を別の書き方に変更",
  },
  tableNote:
    "見落としやすいのは任意プロパティの追加です。変更前のスキーマが未定義のプロパティを許可していると、同じ名前で別の型の値がすでに送られている可能性があります。",
  ciHeading: "CI で互換性をチェックする",
  ciLead:
    "同じ判定をコマンドでも実行できます。終了コードは、互換性ありが 0、破壊的変更が 1、判定できない場合が 2、入力の誤りが 3 です。",
  ciLinks: {
    action: "GitHub Action とパッケージ",
    openapi: "OpenAPI 文書の比較",
  },
  limitsHeading: "対応範囲",
  limits: [
    "スキーマは JSON Schema Draft 2020-12 として読み取ります。$schema に別のドラフトを指定すると未対応と表示します。",
    "ローカルの $ref、$defs、allOf、anyOf、oneOf、not、if と、入れ子のオブジェクトや配列に対応しています。$ref の URL は取得しません。",
    "Draft 2020-12 の format は既定で注釈として扱われるため、変更しても判定は変わりません。",
    "判定できない場合はその旨を表示します。未判定の変更を互換性ありとは表示しません。",
  ],
  limitsLink: "対応キーワードの一覧",
  proof:
    "比較処理は Lean 4 で書かれており、対応キーワードの範囲で「互換性あり」と「破壊的変更」の判定が正しいことを証明しています。JSON の読み取りとキーワードの解釈は証明の対象外です。",
  footer: {
    bio: "バックエンドと Web 開発を中心に、OSS や開発ツールを制作しています。",
    nav: "作者の活動リンク",
    blog: "ブログ (Conao3 Notes)",
    portfolio: "ポートフォリオ",
    portfolioHref: "https://s.conao3.com/ja/portfolio/",
    tools: "公開ツール一覧",
    contributions: "OSS 貢献",
    contributionsHref: "https://s.conao3.com/ja/contributions/",
    article: "JSON Schemaの変更で通らなくなるリクエストを実例のJSONで返すleanpactをLean 4で作った",
    articleHref: "https://s.conao3.com/blog/2026/58e978",
    articleSummary: "判定の仕組みと、oasdiff や jsoncompat との比較を解説しています。",
    spec: "JSON Schema Draft 2020-12",
    privacy: "プライバシーポリシー",
    privacyHref: "https://s.conao3.com/ja/privacy/",
  },
}

export const COPY: Record<Lang, Copy> = { en, ja }
